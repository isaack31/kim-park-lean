"""Build the arXiv source archive from an explicit list of files."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "kim-park-ratios.tex": "paper/kim-park-ratios.tex",
    "anc/README.txt": "monotonicity/README.md",
    "anc/check_constants.py": "monotonicity/check_constants.py",
    "anc/check_increments.cpp": "monotonicity/check_increments.cpp",
    "anc/Increment.lean": "monotonicity/Increment.lean",
    "anc/verify_supremum.py": "verify_supremum.py",
    "anc/verify_trees.py": "verify_trees.py",
}


def main():
    out = ROOT / "tmp" / "kim-park-arxiv.zip"
    out.parent.mkdir(exist_ok=True)
    data = {name: (ROOT / source).read_bytes() for name, source in SOURCES.items()}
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
