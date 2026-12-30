/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Evaluation
public import Mathlib.Topology.Algebra.Field

/-!
# Affine points and coordinatewise convergence

Every section is locally a fraction of global sections on an affine
scheme. This proves the convergence criterion directly for the strong
topology, without separation or finite type assumptions on the scheme
beyond affineness.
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

theorem LiesIn.mono (x : Point r) {U V : X.Opens} (hx : x.LiesIn V) (h : V ≤ U) :
    x.LiesIn U :=
  (x.liesIn_iff _).mpr (h ((x.liesIn_iff _).mp hx))

/-- On the chosen principal open the given section can be evaluated as
a fixed quotient, simultaneously at every point. -/
theorem fraction [IsAffine X] (x : Point r) {U : X.Opens} (hx : x.LiesIn U) (s : Γ(X, U)) :
    ∃ (b a : Γ(X, ⊤)) (n : ℕ), x.eval b ≠ 0 ∧
      ∀ y : Point r, y.eval b ≠ 0 → ∃ h : y.LiesIn U, y.value h s = y.eval a / y.eval b ^ n := by
  obtain ⟨b, hb, hxb⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (V := U) ⟨_, (x.liesIn_iff U).mp hx⟩ trivial
  let u : Γ(X, X.basicOpen b) := X.presheaf.map (homOfLE hb).op s
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj b u
  refine ⟨b, a, n, (x.liesIn_basicOpen_iff b).mp ((x.liesIn_iff _).mpr hxb), ?_⟩
  intro y hy
  have hv := (y.liesIn_basicOpen_iff b).mpr hy
  have hu := LiesIn.mono y hv hb
  let e : Γ(X, X.basicOpen b) →+* k :=
    (y.val.appLE _ ⊤ hv ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
  have hres (c : Γ(X, ⊤)) :
      e (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen b) c) = y.eval c :=
    (y.value_res (X.basicOpen_le b) hv le_rfl c).trans (y.value_top c)
  have hs : e u = y.value hu s := y.value_res hb hv hu s
  refine ⟨hu, (eq_div_iff (pow_ne_zero _ hy)).mpr ?_⟩
  rw [← hs, ← hres, ← hres, ← map_pow, ← map_mul, ha]

variable [TopologicalSpace k] [T2Space k] [IsTopologicalDivisionRing k] [IsAffine X]

theorem tendsto_iff {ι : Type*} {l : Filter ι} {m : ι → Point r} {x : Point r} :
    Tendsto m l (𝓝 x) ↔ ∀ a, Tendsto (fun i => (m i).eval a) l (𝓝 (x.eval a)) := by
  refine ⟨fun h a => ((continuous_eval r a).tendsto x).comp h, fun h => ?_⟩
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨U, s, W, hW, rfl⟩ ⟨hx, hxs⟩
  obtain ⟨b, a, n, hxb, hba⟩ := x.fraction hx s
  obtain ⟨_, he⟩ := hba x hxb
  have hd := (h a).div ((h b).pow n) (pow_ne_zero n hxb)
  have hmem : x.eval a / x.eval b ^ n ∈ W := he ▸ hxs
  filter_upwards [(h b).eventually_ne hxb, hd.eventually (hW.eventually_mem hmem)]
    with i hi hdi
  obtain ⟨hz, hz'⟩ := hba (m i) hi
  exact ⟨hz, hz'.symm ▸ hdi⟩

theorem continuous_iff {T : Type*} [TopologicalSpace T] {m : T → Point r} :
    Continuous m ↔ ∀ a, Continuous (fun i => (m i).eval a) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact forall_comm

end Point

end Nyll.ModuliOfCurves.Comparison
