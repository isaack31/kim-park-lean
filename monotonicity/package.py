"""Bundle the paper, its checks and the tracked Lean sources for arXiv."""
from pathlib import Path
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "kim-park-ratios.tex": "paper/kim-park-ratios.tex",
    "anc/README.txt": "monotonicity/README.md",
}
HELPERS = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Conjectures.lean",
    "verify_trees.py", "verify_supremum.py", "verify_corners.py",
    "Supremum/boxes.py", "Supremum/check.py", "monotonicity/check.py",
    "monotonicity/witness.py", "monotonicity/check_constants.py",
    "monotonicity/check_increments.cpp",
)


def proof_sources():
    # Keep local experiments, build products and generated numerals out of anc/.
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "Conjectures/*.lean", "Supremum/*.lean",
         "monotonicity/*.lean"], cwd=ROOT, text=True,
    ).split("\0")
    paths = sorted(filter(None, tracked))
    if "monotonicity/GrowthComplete.lean" not in paths or "Supremum/Sharp.lean" not in paths:
        raise RuntimeError("expected a Git checkout with the complete Lean proof")
    return {"anc/" + source: source for source in (*HELPERS, *paths)}


def main():
    out = ROOT / "tmp" / "kim-park-arxiv.zip"
    out.parent.mkdir(exist_ok=True)
    data = {name: (ROOT / source).read_bytes() for name, source in (SOURCES | proof_sources()).items()}
    with ZipFile(out, "w") as archive:
        for name, content in data.items():
            entry = ZipInfo(name, date_time=(2026, 12, 13, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)
    with ZipFile(out) as archive:
        if archive.namelist() != list(data) or any(
            archive.read(name) != content for name, content in data.items()
        ):
            raise RuntimeError("arXiv archive verification failed")
    print(out)


if __name__ == "__main__":
    main()
