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
