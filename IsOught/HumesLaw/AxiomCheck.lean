/-
Copyright (c) 2026. Released under the MIT license.
-/
import Lean

/-!
# A build-time axiom guard

`#assert_standard_axioms foo` fails the build unless `foo` depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular it fails if `foo` depends on
`sorryAx`, the axiom left behind by an unfinished proof. `HumesLaw/Axioms.lean` runs it on
every main theorem, next to the human-readable `#print axioms` output.
-/

open Lean Elab Command

/-- Fail unless the named constant depends only on `propext`, `Classical.choice` and
`Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← collectAxioms n
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !standard.contains a)
  unless bad.isEmpty do
    throwError "{n} depends on non-standard axioms: {bad}"
