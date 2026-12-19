"""Run lake env python3 ../check_supplements.py after lake build."""
import subprocess
from pathlib import Path


def main():
    root = Path(__file__).resolve().parent
    for stem in ("Diameter", "Coloring", "PolygonComparison"):
        report = root / "checks" / (stem + ".txt")
        cmd = ["lean", "-j2", "-DwarningAsError=true", str(root / (stem + ".lean"))]
        result = subprocess.run(cmd, stdout=subprocess.PIPE)
        if result.returncode or result.stdout != report.read_bytes():
            print(result.stdout.decode("utf-8", errors="replace"))
            raise SystemExit("Check failed for " + stem + ".lean")
        print("Matched", report.name, flush=True)


if __name__ == "__main__":
    main()
