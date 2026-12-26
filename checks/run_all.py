"""Runs every check in its own process and stops at the first failure."""
import subprocess
import sys
import time
from pathlib import Path

STEPS = [("identities and bounds of Sections 2 and 3", "identities.py"),
         ("the flow on all labelled forests, n <= 7", "flow.py"),
         ("Conjectures 5.7 and 5.8 from the definitions, n <= 7", "graphs.py"),
         ("Conjecture 5.10 from the definition, n <= 7", "matching.py")]

if __name__ == "__main__":
    for title, program in STEPS:
        start = time.time()
        print(title, flush=True)
        if subprocess.run([sys.executable, str(Path(__file__).parent / program)]).returncode != 0:
            sys.exit("CHECK FAILED: " + program)
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
