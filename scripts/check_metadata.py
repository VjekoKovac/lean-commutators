#!/usr/bin/env python3
"""Run selected local checks from a separate PalomarSubmission checkout.

From the project directory, after fetching Lake packages, run

    git clone https://github.com/PalomarRegistry/PalomarSubmission.git ../PalomarSubmission
    git -C ../PalomarSubmission checkout --detach e54accd4d2753bddebc7a485cad6f6ca73ec6df5
    python3 -m pip install --require-hashes -r ../PalomarSubmission/requirements.txt
    python3 scripts/check_metadata.py ../PalomarSubmission

Use Python 3.11 or later with PyYAML. This script sends nothing to the registry.
"""

import hashlib
from pathlib import Path
import platform
import subprocess
import sys

REVISION = "e54accd4d2753bddebc7a485cad6f6ca73ec6df5"
ROOT = Path(__file__).resolve().parents[1]


def head(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True
    ).strip()


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 scripts/check_metadata.py PATH_TO_PALOMAR_SUBMISSION")
    policy = Path(sys.argv[1]).resolve(strict=True)
    if head(policy) != REVISION:
        raise SystemExit(f"Use PalomarRegistry/PalomarSubmission at commit {REVISION}")
    subprocess.run(["git", "-C", str(policy), "diff", "--quiet", "HEAD"], check=True)
    sys.path.insert(0, str(policy))
    import yaml
    from scripts import verify_submission as verifier
    from scripts import submission_contract as contract
    from scripts.source_requirements import inspect_lean_sources, physical_lines

    print(f"PalomarRegistry/PalomarSubmission @ {REVISION}")
    print(f"Python {platform.python_version()}, PyYAML {yaml.__version__}")
    tc = (ROOT / "lean-toolchain").read_text().strip()
    print("Supported Lean release", verifier.supported_toolchain(tc))
    packages = verifier.manifest_packages(ROOT)
    for package in packages:
        directory = verifier.package_checkout(ROOT, package, checkout=ROOT)
        if head(directory) != package["revision"]:
            raise SystemExit(f"Dependency revision mismatch for {package['name']}")
    print("Git revisions matching the manifest", len(packages))
    print("Mathlib toolchain check", verifier.check_mathlib_toolchain(
        ROOT, packages, checkout=ROOT, project_toolchain=tc, project_toolchain_path="lean-toolchain"
    ))
    cfg = verifier.load_comparator_config(ROOT / "comparator.json")
    print("Comparator config", cfg)
    for role in ["challenge", "solution"]:
        module = cfg[role + "_module"]
        other = verifier.shadowing_dependency(module, packages, source=ROOT, checkout=ROOT)
        if other:
            raise SystemExit(f"Module {module} is shadowed by {other}")
        path = ROOT / verifier.module_source_suffix(module)
        data = path.read_bytes()
        count = physical_lines(data.decode("utf-8"))
        if role == "challenge" and (
            len(data) > verifier.MAX_CHALLENGE_BYTES or count > verifier.MAX_CHALLENGE_LINES
        ):
            raise SystemExit("Challenge exceeds source limits")
        print(f"{module} unshadowed, {len(data)} bytes, {count} lines, SHA256 {hashlib.sha256(data).hexdigest()}")
    report, failures = inspect_lean_sources(ROOT)
    if failures:
        raise SystemExit("\n".join(map(str, failures)))
    print("Source headers and line limits", report)
    print("Licence file structure", verifier.repository_license_file(ROOT).name)
    path = ROOT / "formalization.yaml"
    data = contract.load_formalization_metadata(path)
    print("Metadata SHA256", hashlib.sha256(path.read_bytes()).hexdigest())
    print("Metadata fields and taxonomies accepted by load_formalization_metadata")
    print("Declared version", data.get("version"))
    print("Declared licence", data["project"]["license"])
    print("Formalization authors", data["project"]["authors"])
    print("Source category", contract.normalized_provenance(data)["result_origin"])
    print("These checks omit licence detection, registry preparation, rendering and verification.")


if __name__ == "__main__":
    main()
