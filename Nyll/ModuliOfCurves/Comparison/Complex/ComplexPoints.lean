/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.LiftRoots
public import Nyll.ModuliOfCurves.Comparison.IntegralLimit

/-!
# Complex points of finite algebras over the affine line
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

/-- Characters of a complex algebra, with the topology of pointwise convergence. -/
@[ext]
structure ComplexPoint (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Evaluation at this point. -/
  eval : A →ₐ[ℂ] ℂ

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]

instance : TopologicalSpace (ComplexPoint A) :=
  TopologicalSpace.induced (fun x a => x.eval a) inferInstance

theorem embedding : Topology.IsEmbedding (fun (x : ComplexPoint A) (a : A) => x.eval a) :=
  ⟨⟨rfl⟩, fun _ _ h => ComplexPoint.ext (AlgHom.ext (congrFun h))⟩

instance : T2Space (ComplexPoint A) := embedding.t2Space

theorem continuous_eval (a : A) : Continuous (fun x : ComplexPoint A => x.eval a) :=
  (continuous_apply a).comp embedding.continuous

theorem tendsto_iff {ι : Type*} {l : Filter ι} {p : ι → ComplexPoint A} {x : ComplexPoint A} :
    Tendsto p l (𝓝 x) ↔ ∀ a, Tendsto (fun i => (p i).eval a) l (𝓝 (x.eval a)) :=
  embedding.tendsto_nhds_iff.trans tendsto_pi_nhds

variable [Algebra ℂ[X] A]

/-- The finite projection used in Noether normalization. -/
def coord (x : ComplexPoint A) : ℂ := x.eval (algebraMap ℂ[X] A X)

theorem continuous_coord : Continuous (coord (A := A)) := continuous_eval _

variable [IsScalarTower ℂ ℂ[X] A]

theorem base_eval (x : ComplexPoint A) (p : ℂ[X]) :
    x.eval (algebraMap ℂ[X] A p) = p.eval x.coord := by
  have eq : x.eval.comp (IsScalarTower.toAlgHom ℂ ℂ[X] A) = aeval x.coord := by
    apply Polynomial.algHom_ext
    exact (aeval_X _).symm
  exact (DFunLike.congr_fun eq p).trans (congrFun (coe_aeval_eq_eval x.coord) p)

theorem specialize (x : ComplexPoint A) (b : A) (p : ℂ[X][X]) :
    x.eval (aeval b p) = (p.map (evalRingHom x.coord)).eval (x.eval b) := by
  have e : x.eval.toRingHom.comp (algebraMap ℂ[X] A) = evalRingHom x.coord :=
    RingHom.ext (x.base_eval)
  rw [aeval_def, eval_map, ← e]
  exact hom_eval₂ _ _ _ _

theorem root (x : ComplexPoint A) (b : A) :
    ((minpoly ℂ[X] b).map (evalRingHom x.coord)).IsRoot (x.eval b) := by
  rw [IsRoot.def, ← specialize, minpoly.aeval, map_zero]

variable [Module.Finite ℂ[X] A]

/-- The fibers cannot escape to infinity over a bounded region of the base. -/
theorem proper_coord : IsProperMap (coord (A := A)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_coord, ?_⟩
  intro l t ht
  have ha (p : ℂ[X]) : Tendsto (fun y : ComplexPoint A => y.eval (algebraMap ℂ[X] A p))
      l (𝓝 (p.eval t)) := by
    simp only [base_eval]
    exact (p.continuous.tendsto t).comp ht
  obtain ⟨e, he, hE⟩ := limit_of_integral (algebraMap ℂ[X] A) (evalRingHom t)
    (fun y : ComplexPoint A => y.eval.toRingHom) l ha (Algebra.IsIntegral.isIntegral)
  have hc (c : ℂ) : e (algebraMap ℂ A c) = c := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] A]
    exact (DFunLike.congr_fun he (C c)).trans eval_C
  let x : ComplexPoint A := ⟨{ toRingHom := e, commutes' := hc }⟩
  refine ⟨x, (DFunLike.congr_fun he X).trans eval_X, ?_⟩
  change Tendsto id l (𝓝 x)
  exact tendsto_iff.mpr hE

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
