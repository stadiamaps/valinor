//! Writes selected tiles from a tarball or directory to an extract.

use std::{
    collections::HashSet,
    io::{BufWriter, IntoInnerError},
    path::{Path, PathBuf},
};

#[cfg(unix)]
use std::{fs::Permissions, os::unix::fs::PermissionsExt};

use core::num::NonZeroUsize;

use anyhow::{Context, anyhow};
use clap::Args;
use valhalla_graphtile::GraphId;
use valhalla_graphtile::extract::write_extract;
use valhalla_graphtile::tile_provider::{
    DirectoryGraphTileProvider, GraphTileProvider, TarballTileProvider,
};

/// Copy selected tiles from a tarball or directory to an extract
#[derive(Args, Debug)]
pub(crate) struct ExtractArgs {
    /// Path to a source tile extract tarball or tile directory
    source: PathBuf,

    /// Path to the output extract tarball. Replace an existing file on success
    output: PathBuf,

    /// Tile to copy as `level/tile_id`. Repeat this option or use a comma-separated list
    #[arg(
        long = "tile",
        value_name = "LEVEL/TILE_ID",
        required = true,
        value_delimiter = ',',
        value_parser = parse_tile
    )]
    tiles: Vec<GraphId>,
}

fn parse_tile(input: &str) -> anyhow::Result<GraphId> {
    let (level, tile_id) = input
        .split_once('/')
        .ok_or_else(|| anyhow!("expected the level/tile_id form"))?;
    let level = level.parse().context("invalid level")?;
    let tile_id = tile_id.parse().context("invalid tile id")?;
    Ok(GraphId::try_from_components(level, tile_id, 0)?)
}

#[derive(Debug)]
struct ExtractSummary {
    tile_count: usize,
    bytes_written: u64,
}

fn write_sub_extract(args: &ExtractArgs) -> anyhow::Result<ExtractSummary> {
    let bytes_written = if args.source.is_dir() {
        let provider = DirectoryGraphTileProvider::new(args.source.clone(), NonZeroUsize::MIN);
        write_atomically(&provider, &args.tiles, &args.output)?
    } else {
        let provider = TarballTileProvider::new_readonly(&args.source).with_context(|| {
            format!(
                "failed to open source tile extract at {}",
                args.source.display()
            )
        })?;
        write_atomically(&provider, &args.tiles, &args.output)?
    };

    let tile_count = args.tiles.iter().collect::<HashSet<_>>().len();
    Ok(ExtractSummary {
        tile_count,
        bytes_written,
    })
}

/// Writes the extract to a temporary file next to `output`, and then renames it to `output`.
///
/// If the write fails, `output` keeps its previous contents.
fn write_atomically<P: GraphTileProvider>(
    provider: &P,
    tiles: &[GraphId],
    output: &Path,
) -> anyhow::Result<u64> {
    // The rename is atomic only within one file system.
    let output_dir = output
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));

    let mut builder = tempfile::Builder::new();
    builder.prefix(".valinor-extract-").suffix(".tar.partial");
    // Use the permissions of `File::create`, not the owner-only default of `tempfile`.
    #[cfg(unix)]
    builder.permissions(Permissions::from_mode(0o666));
    let temp_file = builder.tempfile_in(output_dir).with_context(|| {
        format!(
            "failed to create a temporary file in {}",
            output_dir.display()
        )
    })?;

    let mut dest = BufWriter::new(temp_file);
    let bytes_written = write_extract(provider, tiles.iter().copied(), &mut dest)
        .context("failed to write the extract")?;
    let temp_file = dest
        .into_inner()
        .map_err(IntoInnerError::into_error)
        .context("failed to flush the output extract")?;
    temp_file
        .as_file()
        .sync_all()
        .context("failed to sync the output extract to disk")?;
    temp_file
        .persist(output)
        .map_err(|error| error.error)
        .with_context(|| {
            format!(
                "failed to move the output extract into place at {}",
                output.display()
            )
        })?;

    Ok(bytes_written)
}

/// Writes the tiles selected by `args` and prints a summary on stderr.
///
/// # Errors
///
/// Returns an error if the source tiles cannot be read or the output cannot be written.
pub(crate) fn run(args: &ExtractArgs) -> anyhow::Result<()> {
    let summary = write_sub_extract(args)?;
    let noun = if summary.tile_count == 1 {
        "tile"
    } else {
        "tiles"
    };
    eprintln!(
        "extracted {} {noun} ({} bytes) to {}",
        summary.tile_count,
        summary.bytes_written,
        args.output.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cli, Commands};
    use clap::Parser;
    use std::fs;
    use valhalla_graphtile::graph_tile::handles::GraphTileHandle;

    fn fixture(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("valhalla-graphtile")
            .join("fixtures")
            .join(name)
    }

    fn tile(level: u8, tile_id: u64) -> GraphId {
        GraphId::try_from_components(level, tile_id, 0).expect("valid tile ID in test")
    }

    #[cfg(not(miri))]
    #[test]
    fn extract_round_trips_from_a_tarball_and_a_directory() {
        let temp_dir = tempfile::tempdir().expect("a temporary directory is created");
        // Select tiles from three levels and repeat one selection to test deduplication.
        let tiles = vec![tile(0, 3015), tile(1, 47_701), tile(2, 763_926)];
        let mut tile_args = tiles.clone();
        tile_args.push(tile(1, 47_701));

        // Test both source types with the same tile selections.
        for (source, name) in [
            (fixture("andorra-tiles.tar"), "from-tarball.tar"),
            (fixture("andorra-tiles"), "from-directory.tar"),
        ] {
            let output = temp_dir.path().join(name);
            let args = ExtractArgs {
                source,
                output: output.clone(),
                tiles: tile_args.clone(),
            };

            // Check the unique tile count and the output size reported by the writer.
            let summary = write_sub_extract(&args).expect("the extract writes cleanly");
            assert_eq!(
                summary.tile_count,
                tiles.len(),
                "The summary must count each tile once"
            );

            let on_disk = fs::metadata(&output).expect("the output exists").len();
            assert_eq!(
                summary.bytes_written, on_disk,
                "The summary must give the size of the output file"
            );

            // Reopen the archive and check that it contains exactly the selected tiles.
            let extract = TarballTileProvider::new_readonly(&output)
                .expect("the generated extract opens cleanly");
            let mut extracted: Vec<GraphId> = extract.tile_ids().copied().collect();
            extracted.sort_unstable();
            let mut expected = tiles.clone();
            expected.sort_unstable();
            assert_eq!(
                extracted, expected,
                "The extract must contain each requested tile once"
            );

            // Compare each extracted payload with the original tile bytes.
            for graph_id in &tiles {
                let handle = extract
                    .get_handle_for_tile_containing(*graph_id)
                    .expect("the extracted tile is readable");
                let path = graph_id.file_path("gph").expect("valid tile path");
                assert_eq!(
                    handle.tile_bytes(),
                    fs::read(fixture("andorra-tiles").join(path))
                        .expect("the source tile is readable")
                );
            }
        }

        // Both output archives must remain, with no temporary files.
        let mut names: Vec<_> = fs::read_dir(temp_dir.path())
            .expect("the directory is readable")
            .map(|entry| entry.expect("the entry is readable").file_name())
            .collect();
        names.sort_unstable();
        assert_eq!(
            names,
            ["from-directory.tar", "from-tarball.tar"],
            "No temporary files must remain after a successful extract"
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn failed_extract_keeps_the_previous_output() {
        let temp_dir = tempfile::tempdir().expect("a temporary directory is created");
        let output = temp_dir.path().join("andorra-sub.tar");
        fs::write(&output, b"previous contents").expect("the previous output is written");

        // Request an absent tile alongside a valid tile.
        let args = ExtractArgs {
            source: fixture("andorra-tiles.tar"),
            output: output.clone(),
            tiles: vec![tile(0, 3015), tile(2, 0)],
        };

        let error = write_sub_extract(&args).expect_err("a missing tile fails the extract");
        assert!(
            format!("{error:#}").contains("tile GraphId 2/0/0"),
            "The error must name the missing tile: {error:#}"
        );

        // Check that the failure preserves the existing output and removes the temporary file.
        assert_eq!(
            fs::read(&output).expect("the previous output still exists"),
            b"previous contents",
            "A failed extract must not change the previous output"
        );
        assert_eq!(
            fs::read_dir(temp_dir.path())
                .expect("the directory is readable")
                .count(),
            1,
            "The temporary file must be removed after a failed extract"
        );
    }

    #[cfg(unix)]
    #[cfg(not(miri))]
    #[test]
    fn output_has_the_permissions_of_a_new_file() {
        let temp_dir = tempfile::tempdir().expect("a temporary directory is created");
        let output = temp_dir.path().join("andorra-sub.tar");
        // Use a reference file to account for the process umask.
        let reference = temp_dir.path().join("reference");
        fs::File::create(&reference).expect("the reference file is created");

        let args = ExtractArgs {
            source: fixture("andorra-tiles.tar"),
            output: output.clone(),
            tiles: vec![tile(0, 3015)],
        };
        write_sub_extract(&args).expect("the extract writes cleanly");

        // The extract must have the same permissions as a file created directly.
        let mode = |path: &Path| {
            fs::metadata(path)
                .expect("the file exists")
                .permissions()
                .mode()
        };
        assert_eq!(
            mode(&output),
            mode(&reference),
            "The output must have the permissions of a file from File::create"
        );
    }

    #[cfg(not(miri))]
    #[test]
    fn corrupt_tile_keeps_output_after_writing_starts() {
        let temp_dir = tempfile::tempdir().expect("temporary directory");
        let source = temp_dir.path().join("tiles");
        // Put a valid tile before a corrupt tile so the writer fails after output starts.
        for (graph_id, bytes) in [
            (
                tile(0, 3015),
                fs::read(fixture("andorra-tiles/0/003/015.gph")).expect("source tile"),
            ),
            (tile(1, 47_701), vec![0; 16]),
        ] {
            let path = source.join(graph_id.file_path("gph").expect("tile path"));
            fs::create_dir_all(path.parent().expect("tile parent")).expect("tile directory");
            fs::write(path, bytes).expect("tile file");
        }

        // Prepare an existing output that the failed write must preserve.
        let output = temp_dir.path().join("output.tar");
        fs::write(&output, b"previous contents").expect("previous output");
        let args = ExtractArgs {
            source,
            output: output.clone(),
            tiles: vec![tile(0, 3015), tile(1, 47_701)],
        };
        let error = write_sub_extract(&args).expect_err("corrupt tile must fail");
        assert!(format!("{error:#}").contains("tile GraphId 1/47701/0"));

        // Preserve the output and source directory, with no temporary file left behind.
        assert_eq!(fs::read(output).expect("output"), b"previous contents");
        assert_eq!(fs::read_dir(temp_dir.path()).expect("directory").count(), 2);
    }

    #[cfg(not(miri))]
    #[test]
    fn failed_extract_does_not_create_output() {
        let temp_dir = tempfile::tempdir().expect("temporary directory");
        // Test missing tiles in both source types, plus a missing source archive.
        for source in [
            fixture("andorra-tiles"),
            fixture("andorra-tiles.tar"),
            temp_dir.path().join("missing.tar"),
        ] {
            let output = temp_dir.path().join("output.tar");
            let args = ExtractArgs {
                source,
                output: output.clone(),
                tiles: vec![tile(2, 0)],
            };
            assert!(write_sub_extract(&args).is_err());
            // A failed extract must leave neither an output file nor a temporary file.
            assert!(!output.exists());
            assert_eq!(fs::read_dir(temp_dir.path()).expect("directory").count(), 0);
        }
    }

    #[cfg(not(miri))]
    #[test]
    fn failed_persist_removes_temporary_file() {
        let temp_dir = tempfile::tempdir().expect("temporary directory");
        let output = temp_dir.path().join("output.tar");
        // A directory at the output path forces replacement to fail after the archive is written.
        fs::create_dir(&output).expect("output directory");
        let args = ExtractArgs {
            source: fixture("andorra-tiles.tar"),
            output: output.clone(),
            tiles: vec![tile(0, 3015)],
        };
        let error = write_sub_extract(&args).expect_err("cannot replace a directory");
        assert!(format!("{error:#}").contains("failed to move the output extract"));

        // Check cleanup while the returned error is still alive.
        assert!(output.is_dir());
        assert_eq!(fs::read_dir(temp_dir.path()).expect("directory").count(), 1);
    }

    #[test]
    fn extract_tiles_accept_repeated_and_comma_separated_options() {
        let cli = Cli::try_parse_from([
            "valinor-cli",
            "extract",
            "in.tar",
            "out.tar",
            "--tile",
            "0/3015,1/47701",
            "--tile",
            "2/763926",
        ])
        .expect("the arguments parse");
        let Commands::Extract(args) = cli.command else {
            panic!("expected the extract subcommand");
        };
        assert_eq!(
            args.tiles,
            [(0, 3015), (1, 47_701), (2, 763_926)].map(|(level, tile_id)| {
                GraphId::try_from_components(level, tile_id, 0).expect("valid tile ID")
            })
        );
    }

    #[test]
    fn extract_tiles_reject_malformed_values() {
        for input in [
            "2",
            "2/763926/7",
            "2/abc",
            "x/0",
            "8/0",
            "256/0",
            "0/4194304",
        ] {
            let error = Cli::try_parse_from([
                "valinor-cli",
                "extract",
                "in.tar",
                "out.tar",
                "--tile",
                input,
            ])
            .expect_err("a malformed tile is rejected");
            assert!(error.to_string().contains(input), "{input}: {error}");
        }
    }

    #[test]
    fn extract_tiles_are_required() {
        assert!(Cli::try_parse_from(["valinor-cli", "extract", "in.tar", "out.tar"]).is_err());
    }
}
