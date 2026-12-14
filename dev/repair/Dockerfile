FROM rust:1.100.1-bookworm@sha256:e8e9a26557403bec5a37ba8b0c3f57ec0992f984ade7dee820071ab418a86b85 AS inputs
WORKDIR /build
COPY project/ .
RUN cargo fetch --locked
COPY crates /tmp/crates
RUN --network=none set -eu; \
    mkdir /trusted; \
    while read -r sum pkg; do \
      archive=$(find "$CARGO_HOME/registry/cache" -name "$pkg.crate"); \
      echo "$sum  $archive" | sha256sum -c -; \
      tar -C /trusted -xf "$archive"; \
      mkdir -p "/original/$pkg"; cp -r "/trusted/$pkg/src" "/original/$pkg/"; \
    done </tmp/crates
FROM scratch AS source
COPY --from=inputs /original/ /

FROM inputs AS compiler
RUN apt-get update && apt-get -y --no-install-recommends install gcc-mingw-w64-x86-64 && rustup target add x86_64-pc-windows-gnu
RUN --network=none rustc --edition=2021 repair/verify.rs -o /verify
FROM compiler AS baseline
COPY checks/ /checks/
RUN --network=none /verify before && touch /passed

FROM compiler AS patched
COPY changed/ /trusted/
COPY patched/ ./
FROM patched AS regression
COPY --from=baseline /passed /baseline
COPY checks/ /checks/
RUN --network=none /verify after && cargo test --locked --offline --lib --bins && touch /passed
FROM patched AS binaries
COPY --from=regression /passed /regression
RUN --network=none cargo build --locked --offline --release --bin cscl-exp && \
    cargo build --locked --offline --release --target x86_64-pc-windows-gnu --bin cscl-dev
FROM scratch AS result
COPY --from=binaries /build/target/release/cscl-exp /cscl-exp
COPY --from=binaries /build/target/x86_64-pc-windows-gnu/release/cscl-dev.exe /cscl-dev.exe
COPY --from=binaries /build/Cargo.lock /Cargo.lock
