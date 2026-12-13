FROM node:24-bookworm-slim AS node
FROM ubuntu:24.04
ENV LANG=C.UTF-8 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
# Keep Codex's build-time arg0 helpers out of the image layers.
RUN --mount=type=tmpfs,target=/mnt/codex-probe \
    --mount=type=secret,id=ca \
    --mount=type=bind,from=node,source=/usr/local,target=/node \
    --mount=type=bind,target=/src \
    apt-get update && DEBIAN_FRONTEND=noninteractive apt-get -y upgrade \
 && apt-get install -y --no-install-recommends ca-certificates git gh curl python3 python3-yaml \
    elan zstd gcc libc6-dev make ripgrep less openssh-client jq unzip \
 && rm -rf /var/lib/apt/lists/* \
 && cp -a /node/. /usr/local/ \
 && if [ -f /run/secrets/ca ]; then export NODE_EXTRA_CA_CERTS=/run/secrets/ca; fi \
 && npm install --global --no-audit --no-fund \
        --allow-scripts=@anthropic-ai/claude-code @openai/codex@latest @anthropic-ai/claude-code@latest \
 && npm cache clean --force \
 && install -m 755 /src/start.sh /usr/local/bin/cscl \
 && install -m 755 /src/check.sh /usr/local/bin/cscl-check \
 && install -m 644 /src/elf.py /usr/local/lib/cscl-elf.py \
 && python3 -c 'import yaml' && git init -q --object-format=sha256 /tmp/test-git \
 && node --version \
 && install -d -o ubuntu -g ubuntu -m 700 /mnt/codex-probe/home \
 && runuser -u ubuntu -- env CODEX_HOME=/mnt/codex-probe/home codex --version \
 && runuser -u ubuntu -- claude --version && gh --version && elan --version
USER ubuntu
ENTRYPOINT ["/usr/local/bin/cscl"]
CMD ["bash"]
