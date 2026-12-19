"""After lake build, run lake env python3 ../check_reports.py in UltrametricPotentials."""
from pathlib import Path
import subprocess


def commands():
    audits = sorted(Path(".").glob("*Audit.lean"))
    if len(audits) != 28:
        raise SystemExit("Run from the supplied UltrametricPotentials directory (28 audits).")
    for path in audits:
        prefix = path.stem[:-len("Audit")].lower().replace("goodminimum", "good-minimum")
        report = Path((prefix + "-" if prefix else "") + "audit-output.txt")
        yield ["lean", "-j1", "-DwarningAsError=true", path.name], report
    yield ["lean", "-j2", "-DwarningAsError=true", "CheckWolenski.lean"], Path("verification/wolenski-audit.txt")
    yield ["lean", "-j3", "-DwarningAsError=true", "CheckTransport.lean"], Path("verification/transport-statements.txt")
    yield ["lean", "-j3", "-DwarningAsError=true", "verification/TransportAxioms.lean"], Path("verification/transport-axioms.txt")
    yield ["bash", "verification/replay.sh"], Path("verification/kernel-replay.txt")


def main():
    for cmd, report in commands():
        actual = subprocess.check_output(cmd)
        if actual != report.read_bytes():
            raise SystemExit("Report differs from " + str(report) +
                             ". Rerun " + " ".join(cmd) + " and inspect the output.")
        print("Matched", report, flush=True)


if __name__ == "__main__":
    main()
