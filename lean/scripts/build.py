"""Build all local Lean modules (imported [A26] libraries and ExactMatching) in single-module topological order."""
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess


LOCAL_LIBS = ("Ov", "Nc", "NS1", "Paper", "ExactMatching")


def main():
    root = Path(__file__).resolve().parents[1]
    paths = [root / "ExactMatching.lean"]
    for lib in LOCAL_LIBS:
        lib_dir = root / lib
        if lib_dir.is_dir():
            paths.extend(sorted(lib_dir.rglob("*.lean")))
    prefixes = tuple(f"{lib}." for lib in LOCAL_LIBS)
    graph = {}
    for path in paths:
        name = ".".join(path.relative_to(root).with_suffix("").parts)
        imports = re.findall(r"^(?:public )?import\s+([^\n]+)", path.read_text(), re.M)
        graph[name] = sorted({
            word for line in imports for word in line.split()
            if word in LOCAL_LIBS or word.startswith(prefixes)
        })
    missing = set().union(*graph.values()) - graph.keys()
    if missing:
        raise ValueError(f"Missing local modules: {sorted(missing)}")
    order = list(TopologicalSorter(graph).static_order())
    for index, name in enumerate(order, 1):
        print(f"Building module {index} of {len(order)}: {name}", flush=True)
        subprocess.run(["lake", "-q", "build", f"+{name}:leanArts"], cwd=root, check=True)


if __name__ == "__main__":
    main()
