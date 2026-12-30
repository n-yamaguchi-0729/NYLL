/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.ValuedPoints
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Evaluation of sections on rational points

The nonvanishing locus of a regular function is precisely the inverse
image of the corresponding principal open. Evaluations separate the
rational points of an affine scheme.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Filter Set
open scoped Topology

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {r : X ⟶ Spec (.of k)}
  {s : Y ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}

namespace Point

/-- The ring map giving the values of global regular functions. -/
def eval (x : Point r) : Γ(X, ⊤) →+* k :=
  (x.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

theorem eval_push {f : X ⟶ Y} (hf : f ≫ s = r) (x : Point r) (a : Γ(Y, ⊤)) :
    (push f hf x).eval a = x.eval (f.appTop a) :=
  congrArg (fun φ : Γ(Y, ⊤) ⟶ Γ(Spec (.of k), ⊤) => (Scheme.ΓSpecIso (.of k)).hom (φ a))
    (Scheme.Hom.comp_appTop x.val f)

theorem value_top (x : Point r) (a : Γ(X, ⊤)) : x.value (U := ⊤) le_rfl a = x.eval a :=
  congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(Spec (.of k), ⊤) => (Scheme.ΓSpecIso (.of k)).hom (φ a))
    (x.val.app_eq_appLE (U := ⊤)).symm

theorem value_res (x : Point r) {U V : X.Opens} (h : V ≤ U) (hx : x.LiesIn V)
    (hx' : x.LiesIn U) (a : Γ(X, U)) :
    x.value hx (X.presheaf.map (homOfLE h).op a) = x.value hx' a :=
  congrArg (fun φ : Γ(X, U) ⟶ Γ(Spec (.of k), ⊤) => (Scheme.ΓSpecIso (.of k)).hom (φ a))
    (x.val.map_appLE hx (homOfLE h).op)

theorem liesIn_iff (x : Point r) (U : X.Opens) :
    x.LiesIn U ↔ x.val (IsLocalRing.closedPoint k) ∈ U := by
  refine ⟨fun h => h (show IsLocalRing.closedPoint k ∈
    (⊤ : (Spec (.of k)).Opens) from trivial), fun h z _ => ?_⟩
  change x.val z ∈ U
  rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
  exact h

theorem liesIn_basicOpen_iff (x : Point r) (a : Γ(X, ⊤)) :
    x.LiesIn (X.basicOpen a) ↔ x.eval a ≠ 0 := by
  unfold LiesIn
  rw [Scheme.preimage_basicOpen_top]
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  constructor
  · intro h hz
    have h0 : x.val.appTop a = 0 := e.injective (hz.trans e.map_zero.symm)
    rw [h0, Scheme.basicOpen_zero] at h
    exact h (show IsLocalRing.closedPoint k ∈ (⊤ : (Spec (.of k)).Opens) from trivial)
  · intro h
    have h' : IsUnit (x.val.appTop a) := by
      have hu : IsUnit (e (x.val.appTop a)) := isUnit_iff_ne_zero.mpr h
      simpa only [RingEquiv.symm_apply_apply] using hu.map e.symm
    rw [Scheme.basicOpen_of_isUnit _ h']

theorem eval_ext [IsAffine X] {x y : Point r} (h : ∀ a, x.eval a = y.eval a) : x = y := by
  apply Point.ext
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (.of k)).hom]
  exact ConcreteCategory.hom_ext _ _ h

theorem continuous_eval [TopologicalSpace k] (r : X ⟶ Spec (.of k)) (a : Γ(X, ⊤)) :
    Continuous (fun x : Point r => x.eval a) := by
  rw [continuous_def]
  intro W hW
  convert isOpen_value r ⊤ a hW using 1
  ext x
  change x.eval a ∈ W ↔ ∃ h : x.LiesIn ⊤, x.value h a ∈ W
  exact ⟨fun h => ⟨le_rfl, (x.value_top a).symm ▸ h⟩, fun ⟨_, h⟩ => (x.value_top a) ▸ h⟩

instance [TopologicalSpace k] [T2Space k] [IsAffine X] : T2Space (Point r) := by
  let f : Point r → (Γ(X, ⊤) → k) := fun x a => x.eval a
  have hf : Continuous f := continuous_pi (continuous_eval r)
  have hi : Function.Injective f := fun _ _ h => eval_ext (congrFun h)
  exact T2Space.of_injective_continuous hi hf

end Point

end Nyll.ModuliOfCurves.Comparison
