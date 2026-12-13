FROM rust:1.100.1-bookworm@sha256:e8e9a26557403bec5a37ba8b0c3f57ec0992f984ade7dee820071ab418a86b85 AS builder
RUN apt-get update && apt-get -y --no-install-recommends install gcc-mingw-w64-x86-64 && rustup target add x86_64-pc-windows-gnu
WORKDIR /build
COPY project/ .
RUN cargo fetch --locked
COPY fixes /tmp/fixes
RUN --network=none set -eu; \
    crate=$(find "$CARGO_HOME/registry/cache" -name serde_json-1.0.154.crate); \
    echo "e7e9cc8b1b85264074fbcc02a88680c4096b1e47df8f739dceb03bf482f04bd6  $crate" | sha256sum -c -; \
    tar -xf "$crate"; \
    cd serde_json-1.0.154; \
    git apply --include='src/*' /tmp/fixes/54ccea48.diff; \
    git apply --include='src/*' /tmp/fixes/4cfdc283.diff; \
    sha256sum -c /build/repair/backport.sha256; \
    cd ..; printf '\n[patch.crates-io]\nserde_json = { path = "serde_json-1.0.154" }\n' >> Cargo.toml; \
    cargo update -p serde_json --offline; \
    cargo test --locked --offline --lib --bins --features serde_json/raw_value; \
    cargo build --locked --offline --release --bin cscl-exp; \
    cargo build --locked --offline --release --target x86_64-pc-windows-gnu --bin cscl-dev
FROM scratch
COPY --from=builder /build/target/release/cscl-exp /cscl-exp
COPY --from=builder /build/target/x86_64-pc-windows-gnu/release/cscl-dev.exe /cscl-dev.exe
COPY --from=builder /build/Cargo.lock /Cargo.lock
