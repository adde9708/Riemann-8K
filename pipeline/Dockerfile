FROM python:3.11-slim
COPY bin /lean/bin
COPY lib /lean/lib
COPY LICENSE LICENSES /lean/
COPY Replay.lean Guard.lean /worker/
WORKDIR /worker
USER 65534:65534
ENTRYPOINT ["/lean/bin/lean", "--run", "Replay.lean", "-", "Guard.lean"]
