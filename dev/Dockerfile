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
 && install -d /usr/local/lib/cscl \
 && install -m 755 /src/experiment.py /usr/local/bin/cscl-exp \
 && install -m 755 /src/session.py /usr/local/bin/cscl-session \
 && install -m 755 /src/push.sh /usr/local/bin/cscl-pre-push \
 && install -m 755 /src/gate.py /usr/local/lib/cscl/gate.py \
 && ln -s /usr/local/lib/cscl/gate.py /usr/local/bin/cscl-gate \
 && install -m 755 /src/replay.py /usr/local/bin/cscl-replay \
 && install -m 644 /src/exit42.yaml /usr/local/bin/exit42.yaml \
 && cscl-replay --generate >/dev/null \
 && python3 -c 'import yaml' && git init -q --object-format=sha256 /tmp/test-git \
 && node --version > /usr/local/share/cscl-versions \
 && install -d -o ubuntu -g ubuntu -m 700 /mnt/codex-probe/home \
 && runuser -u ubuntu -- env CODEX_HOME=/mnt/codex-probe/home codex --version >> /usr/local/share/cscl-versions \
 && runuser -u ubuntu -- claude --version >> /usr/local/share/cscl-versions \
 && cat /usr/local/share/cscl-versions && gh --version && elan --version
LABEL org.cscl.dev=1
USER ubuntu
ENTRYPOINT ["/usr/local/bin/cscl"]
CMD ["bash"]
