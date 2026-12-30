"""Stage the Lake project outside the source tree, retaining its compiled dependencies."""

import json
import os
import shutil
import sys
from pathlib import Path


def build_directory(value):
    repository = Path(__file__).resolve().parents[1]
    destination = Path(value).resolve()
    if destination == repository or repository in destination.parents:
        raise SystemExit("Choose a BUILD_DIR outside the source repository.")
    return destination


def stage(destination):
    source = Path(__file__).resolve().parents[1] / "formal"
    project = destination / "formal"
    project.mkdir(parents=True, exist_ok=True)
    record = destination / ".accelerated-gn-formal.json"
    previous = json.loads(record.read_text()) if record.exists() else []
    current = []
    for folder, directories, files in os.walk(source):
        directories[:] = sorted(d for d in directories if not d.startswith(".") and d != "__pycache__")
        for name in sorted(files):
            if name.startswith(".") or Path(name).suffix not in {".lean", ".py", ".toml", ".json", ".md", ".txt", ""}:
                continue
            path = Path(folder) / name
            relative = path.relative_to(source)
            target = project / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.is_file() or target.read_bytes() != path.read_bytes():
                shutil.copy2(path, target)
            current.append(relative.as_posix())
    for name in set(previous).difference(current):
        stale = project / name
        if stale.resolve().is_relative_to(project) and stale.is_file():
            stale.unlink()
    record.write_text(json.dumps(current, indent=2) + "\n")


if __name__ == "__main__":
    root = build_directory(sys.argv[1])
    if sys.argv[2:] == ["--check"]:
        root.mkdir(parents=True, exist_ok=True)
    else:
        stage(root)
