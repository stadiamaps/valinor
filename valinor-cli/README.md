# Valinor CLI

A CLI tool for inspecting Valhalla graphs.
Use this tool to debug graph data during Valinor development.

## Get edge data

The `get-edge` command takes a Valhalla JSON configuration and a graph ID.
Use a u64 integer or the `level/tile_id/index` form for the graph ID.
The command prints JSON with edge data and live traffic, when available.

```shell
RUST_LOG=info cargo run --package valinor-cli -- get-edge ~/valhalla-docker/valhalla/valhalla.json 901881911882
```

Place the configuration path after `get-edge`.

Run `valinor-cli help get-edge` for command help.

## Extract selected tiles

The `extract` command copies selected tiles from a tile directory or tarball.
It uses the extract writer from `valhalla-graphtile`.
It does not need a Valhalla configuration.

```shell
cargo run --package valinor-cli -- extract tiles.tar subset.tar --tile 0/3015,1/47701 --tile 2/763926
cargo run --package valinor-cli -- extract ./tiles subset.tar --tile 2/763926
```

Use `level/tile_id` for each tile.
Repeat `--tile` or use a comma-separated list.
The output contains each selected tile once, with its original bytes.
The command prints the tile count and output size to stderr.

The command writes a temporary file in the output directory, then replaces the output file.
If the command fails before replacement, it preserves the existing output.
The output directory must exist.
Keep the source tiles unchanged while the command runs.

Run `valinor-cli help extract` for command help.
