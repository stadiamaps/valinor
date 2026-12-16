#![cfg(not(miri))]

use std::{fs, path::PathBuf, process::Command};
use valhalla_graphtile::GraphId;
use valhalla_graphtile::tile_provider::TarballTileProvider;

#[test]
fn extract_binary_replaces_output_and_reports_a_summary() {
    let temp_dir = tempfile::tempdir().expect("temporary directory");
    let source = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../valhalla-graphtile/fixtures/andorra-tiles.tar");
    let output = temp_dir.path().join("subset.tar");
    fs::write(&output, b"previous contents").expect("previous output");
    let result = Command::new(env!("CARGO_BIN_EXE_valinor-cli"))
        .current_dir(temp_dir.path())
        .env_remove("VALHALLA_CONFIG")
        .env_remove("RUST_LOG")
        .arg("extract")
        .arg(source)
        .args(["subset.tar", "--tile", "0/3015,0/3015"])
        .output()
        .expect("run CLI");
    assert!(result.status.success(), "{result:?}");
    assert!(result.stdout.is_empty(), "{result:?}");
    let size = fs::metadata(&output).expect("output metadata").len();
    assert_eq!(
        String::from_utf8(result.stderr).expect("UTF-8 summary"),
        format!("extracted 1 tile ({size} bytes) to subset.tar\n")
    );
    let extract = TarballTileProvider::new_readonly(&output).expect("read output extract");
    assert_eq!(
        extract.tile_ids().copied().collect::<Vec<_>>(),
        vec![GraphId::try_from_components(0, 3015, 0).expect("tile ID")]
    );
    assert_eq!(fs::read_dir(temp_dir.path()).expect("directory").count(), 1);
}
