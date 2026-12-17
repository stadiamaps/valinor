# Ilúvatar - An alternative to Valhalla's Odin Service

Sorry (not sorry); couldn't resist the name :P
Be thankful that there is no tortured acronym or attempt to force diacritics everywhere.

## What is this?

This is an attempt at an alternate narrative builder for Valhalla.
Actually, that's not the whole truth...
Odin is a rather complex service that is responsible for, among other things,
response serialization (this nominally lives in Tyr, but Tyr is not a service; it's a library)
and even for the final handling of the `/status` endpoint.

This aims to be a drop-in replacement for Odin,
but written in idiomatic Rust to make it easier to improve, extend, and debug.

## Why?

The narrative builder is pretty arcane.
It works excellently most of the time, but debugging edge cases is a huge pain.

Additionally, we've occasionally extended / modified the response format,
most recently around voice and banner instructions to support turn-by-turn navigation.
These PRs are quite large, painful, and error-prone in C++.

So this is an experimental alternative in Rust.

## How to run

First, you'll need to run `valhalla_service` in a slightly special way to override only a single service.
Upstream `valhalla_service` is best viewed as a "reference implementation" that complex setups usually need to modify anyways.
The following is the simplest _development_ setup.

First, we need to modify valhalla_service so that it does NOT start its own Odin workers.
Keep the proxy, but don't spawn the Odin worker threads.
You can just comment out the loop that spawns these near the end of `valhalla_service.cc`.

By default, `valhalla_service` uses in-process sockets which are significantly faster than IPC.
This is a single flag that applies to all services.
For dev, we'll disable that.

``` shell
valhalla_service --inproc-sockets=false valhalla.json
```

After valhalla_service is running, we can start Illuvatar.

``` shell
just illuvatar  # Optionally specify socket paths directly here; otherwise use the defaults in /tmp
```

There are definitely some bugs around reconnect in case you make changes and relaunch the service,
but it should be workable enough for most testing.
