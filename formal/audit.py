"""Inspect the kernel dependencies of the compiled project, including the vendored libraries."""

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def modules_below(directory):
    return sorted(".".join(path.relative_to(directory).with_suffix("").parts)
                  for path in directory.rglob("*.lean"))


def main():
    own = ["AcceleratedGN"] + ["AcceleratedGN." + name
                               for name in modules_below(ROOT / "AcceleratedGN")]
    prior = modules_below(ROOT / "prior")
    modules = own + prior
    imports = "".join("import " + name + "\n" for name in modules)
    names = ", ".join(json.dumps(name) for name in modules)
    query = imports + "import Lean\nopen Lean Elab Command\n" + """
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let selected : Std.HashSet String := Std.HashSet.ofList [MODULES]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut proofs : Nat := 0
  let mut defs : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless selected.contains (env.header.moduleNames[idx.toNat]!).toString do continue
    match info with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ | .opaqueInfo _ => defs := defs + 1
    | .axiomInfo _ => throwError "Project axiom {name}"
    | _ => continue
    let deps ← collectAxioms name
    let extra := deps.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError "Unexpected dependencies of {name}: {extra}"
  unless proofs > 0 do throwError "No project theorems were loaded"
  logInfo m!"Checked {proofs} theorems and {defs} definitions across {selected.size} modules. Standard Lean axioms only."
""".replace("MODULES", names)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=query, text=True, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
