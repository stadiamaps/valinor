//! Shows directed edge data from a Valhalla configuration.

use std::{
    fs,
    path::{Path, PathBuf},
};

use anyhow::{Context, anyhow};
use clap::Args;
use serde_json::Value as JsonValue;
use tracing::info;
use valhalla_graphtile::tile_provider::TrafficTileProvider;
use valhalla_graphtile::{
    GraphId,
    graph_tile::GraphTile,
    tile_provider::{DirectoryGraphTileProvider, GraphTileProvider, TarballTileProvider},
};

/// Show directed edge data, with live traffic when available
#[derive(Args, Debug)]
pub(crate) struct GetEdgeArgs {
    /// Path to the Valhalla JSON configuration
    #[arg(env)]
    valhalla_config: PathBuf,

    /// Graph ID as a `u64` integer or `level/tile_id/index`
    #[arg(value_parser = parse_graph_id)]
    pub(crate) graph_id: GraphId,
}

fn parse_graph_id(input: &str) -> anyhow::Result<GraphId> {
    if let Ok(id) = input.parse::<u64>() {
        return Ok(GraphId::try_from_id(id)?);
    }

    let parts: Vec<&str> = input.split('/').collect();
    let [level, tile_id, index] = parts[..] else {
        return Err(anyhow!(
            "invalid graph ID format: use a u64 integer or level/tile_id/index"
        ));
    };
    let level = level.parse().context("invalid level in graph id")?;
    let tile_id = tile_id.parse().context("invalid tile id in graph id")?;
    let index = index.parse().context("invalid index in graph id")?;
    Ok(GraphId::try_from_components(level, tile_id, index)?)
}

#[derive(Debug, Clone)]
struct DataSources {
    routing_graph: Option<RoutingGraphDataSource>,
    traffic_extract: Option<PathBuf>,
}

#[derive(Debug, Clone)]
enum RoutingGraphDataSource {
    Tarball(PathBuf),
    TileDir(PathBuf),
}

fn parse_valhalla_data_paths(path: &Path) -> anyhow::Result<DataSources> {
    let bytes =
        fs::read(path).with_context(|| format!("failed to read config at {}", path.display()))?;
    let json: JsonValue =
        serde_json::from_slice(&bytes).context("invalid JSON in Valhalla config")?;

    let get_path_if_exists = |key: &str| -> Option<PathBuf> {
        if let JsonValue::String(s) = &json["mjolnir"][key]
            && !s.is_empty()
            && fs::exists(s).unwrap_or_default()
        {
            Some(PathBuf::from(s))
        } else {
            None
        }
    };

    let tile_extract = get_path_if_exists("tile_extract");
    let tile_dir = get_path_if_exists("tile_dir");
    let traffic_extract = get_path_if_exists("traffic_extract");
    Ok(DataSources {
        routing_graph: match (tile_extract, tile_dir) {
            (Some(tarball), _) => Some(RoutingGraphDataSource::Tarball(tarball)),
            (_, Some(dir)) => Some(RoutingGraphDataSource::TileDir(dir)),
            (None, None) => None,
        },
        traffic_extract,
    })
}

fn pretty_print_edge_info<T: GraphTileProvider>(
    provider: &T,
    traffic_provider: Option<&TrafficTileProvider<false>>,
    gid: GraphId,
) -> anyhow::Result<()> {
    let output = provider.with_tile_containing(gid, |tile| {
        let edge = tile.get_directed_edge(gid)?;
        let edge_info = tile.get_edge_info(edge)?;
        let traffic_info = traffic_provider.map(|tp| {
            // SAFETY: Traffic data must have valid headers and aligned 64-bit speed records.
            unsafe { tp.get_speeds_for_edge(gid).ok() }
        });

        Ok::<JsonValue, anyhow::Error>(serde_json::json!({
            "graph_id": gid,
            "directed_edge": edge,
            "edge_info": edge_info,
            "traffic": traffic_info,
        }))
    })??;
    println!("{}", serde_json::to_string_pretty(&output)?);
    Ok(())
}

/// Prints edge data for the configuration and graph ID in `args`.
///
/// # Errors
///
/// Returns an error if the configuration, tiles, or edge data cannot be read.
pub(crate) fn run(args: &GetEdgeArgs) -> anyhow::Result<()> {
    let gid = args.graph_id;
    let sources = parse_valhalla_data_paths(&args.valhalla_config)?;
    let traffic_extract = if let Some(path) = sources.traffic_extract {
        info!(path = path.to_str(), "use traffic extract");
        Some(TrafficTileProvider::new_readonly(path)?)
    } else {
        info!("no traffic extract found");
        None
    };

    if let Some(graph) = sources.routing_graph {
        match graph {
            RoutingGraphDataSource::Tarball(path) => {
                info!(path = path.to_str(), "use tarball tile extract");

                let provider = TarballTileProvider::new_readonly(&path)?;
                pretty_print_edge_info(&provider, traffic_extract.as_ref(), gid)
            }
            RoutingGraphDataSource::TileDir(path) => {
                info!(path = path.to_str(), "use tile directory");

                let provider = DirectoryGraphTileProvider::new(path, core::num::NonZeroUsize::MIN);
                pretty_print_edge_info(&provider, traffic_extract.as_ref(), gid)
            }
        }
    } else {
        Err(anyhow!(
            "no routing graph source found: set 'tile_extract' or 'tile_dir' in the config"
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cli, Commands};
    use clap::Parser;

    #[test]
    fn get_edge_accepts_both_graph_id_forms() {
        let expected = GraphId::try_from_components(2, 762_485, 42).expect("valid graph ID");
        for input in [expected.value().to_string(), "2/762485/42".to_string()] {
            let cli = Cli::try_parse_from(["valinor-cli", "get-edge", "valhalla.json", &input])
                .expect("the arguments parse");
            let Commands::GetEdge(args) = cli.command else {
                panic!("expected the get-edge subcommand");
            };
            assert_eq!(args.graph_id, expected);
        }
    }

    #[test]
    fn get_edge_rejects_malformed_graph_ids() {
        for input in [
            "2/762485",
            "2/762485/42/0",
            "2/762485/x",
            "x/0/0",
            "8/0/0",
            "256/0/0",
            "0/4194304/0",
            "0/0/2097152",
            "70368744177663",
        ] {
            let error = Cli::try_parse_from(["valinor-cli", "get-edge", "valhalla.json", input])
                .expect_err("a malformed graph ID is rejected");
            assert!(error.to_string().contains(input), "{input}: {error}");
        }
    }

    #[test]
    fn get_edge_requires_a_config_and_an_edge() {
        for arguments in [
            vec!["valinor-cli", "get-edge"],
            vec!["valinor-cli", "get-edge", "valhalla.json"],
        ] {
            assert!(Cli::try_parse_from(arguments).is_err());
        }
    }
}
