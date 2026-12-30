/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.Local.AdicCompletionTorsionReflection
public import Nyll.EtaleFundamentalGroups.Purity.Local.MaximalAdicCompletion
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumCover
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
import StacksFrontier.RingTheory.AdicCompletion.QuotientBijective
import StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingComplex.Exact
import Nyll.SchemeTheory.RingTheory.AdicCompletion.FaithfullyFlat
import StacksFrontier.RingTheory.Localization.Glueing.Modules

/-!
# The mixed completion/localization equalizer

For a Noetherian local ring, a module is the fibre product of its
maximal-adic completion and its restrictions to the chosen principal cover
of the punctured spectrum.  The overlap is computed by localizing the
completed module at the same generators.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing
open scoped TensorProduct

universe u v w

/-- If an element vanishes after localization at each member of a
family spanning `I`, then some power of `I` annihilates it. -/
theorem exists_pow_annihilates_of_localizedModule_mk_eq_zero
    {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I.FG) {ι : Type w}
    (f : ι → R) (hspan : Ideal.span (Set.range f) = I)
    (x : M)
    (hx : ∀ i, LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M x = 0) :
    ∃ n : ℕ, ∀ r : (I ^ n : Ideal R), r.val • x = 0 := by
  let A : Ideal R := (Submodule.span R {x}).annihilator
  have hf : ∀ i, f i ∈ A.radical := by
    intro i
    rw [Ideal.mem_radical_iff]
    obtain ⟨n, hn⟩ := ModuleGluingData.exists_pow_smul_eq_zero_of_mk_eq_zero (f i) x (hx i)
    exact ⟨n, (Submodule.mem_annihilator_span_singleton x _).mpr hn⟩
  have hle : I ≤ A.radical := by
    rw [← hspan]
    exact Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hf i
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hI
  refine ⟨n, fun r ↦ ?_⟩
  exact (Submodule.mem_annihilator_span_singleton x r.val).mp (hn r.property)

section MaximalAdic

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

namespace MaximalAdicCompletionMixed

/-- The completion of the local base at its maximal ideal. -/
abbrev Rhat := AdicCompletion (maximalIdeal R) R

/-- Indices for the chosen principal cover of the punctured spectrum. -/
abbrev GeneratorIndex :=
  AlgebraicGeometry.Scheme.puncturedSpectrumGeneratorIndex R

/-- The generator defining the indexed principal open. -/
abbrev generator (i : GeneratorIndex R) : R :=
  AlgebraicGeometry.Scheme.puncturedSpectrumGenerator R i

end MaximalAdicCompletionMixed

open MaximalAdicCompletionMixed

/-- The completion component together with localized components on the
chosen principal cover of the punctured spectrum. -/
abbrev MaximalAdicCompletionMixedSource :=
  (Rhat R ⊗[R] M) ×
    ((i : GeneratorIndex R) →
      LocalizedModule (Submonoid.powers (generator R i)) M)

/-- The common overlap of the completion and punctured-localization
components. -/
abbrev MaximalAdicCompletionMixedTarget :=
  (i : GeneratorIndex R) →
    LocalizedModule (Submonoid.powers (generator R i)) (Rhat R ⊗[R] M)

/-- Restrict the completed component to every chosen principal open. -/
def maximalAdicCompletionMixedLeft :
    MaximalAdicCompletionMixedSource R M →ₗ[R]
      MaximalAdicCompletionMixedTarget R M :=
  LinearMap.pi fun i ↦
    (LocalizedModule.mkLinearMap
      (Submonoid.powers (generator R i)) (Rhat R ⊗[R] M)).comp
      (LinearMap.fst R _ _)

/-- Extend every punctured-localization component to the completed module. -/
def maximalAdicCompletionMixedRight :
    MaximalAdicCompletionMixedSource R M →ₗ[R]
      MaximalAdicCompletionMixedTarget R M :=
  LinearMap.pi fun i ↦
    (IsLocalizedModule.map (Submonoid.powers (generator R i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i)) M)
      (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i))
        (Rhat R ⊗[R] M))
      (TensorProduct.mk R (Rhat R) M 1)).comp
      ((LinearMap.proj i).comp (LinearMap.snd R _ _))

omit [IsNoetherianRing R] in
@[simp]
theorem maximalAdicCompletionMixedLeft_apply
    (x : MaximalAdicCompletionMixedSource R M)
    (i : GeneratorIndex R) :
    maximalAdicCompletionMixedLeft R M x i =
      LocalizedModule.mk x.1 1 :=
  rfl

omit [IsNoetherianRing R] in
@[simp]
theorem maximalAdicCompletionMixedRight_apply
    (x : MaximalAdicCompletionMixedSource R M)
    (i : GeneratorIndex R) :
    maximalAdicCompletionMixedRight R M x i =
      IsLocalizedModule.map (Submonoid.powers (generator R i))
        (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i)) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i))
          (Rhat R ⊗[R] M))
        (TensorProduct.mk R (Rhat R) M 1) (x.2 i) :=
  rfl

/-- The canonical pair consisting of completion and punctured restrictions. -/
def maximalAdicCompletionMixedPairMap :
    M →ₗ[R] MaximalAdicCompletionMixedSource R M :=
  (TensorProduct.mk R (Rhat R) M 1).prod <|
    LinearMap.pi fun i ↦
      LocalizedModule.mkLinearMap (Submonoid.powers (generator R i)) M

/-- The canonical map into the mixed completion/localization equalizer. -/
def maximalAdicCompletionMixedEqualizerMap :
    M →ₗ[R] LinearMap.eqLocus
      (maximalAdicCompletionMixedLeft R M)
      (maximalAdicCompletionMixedRight R M) :=
  LinearMap.codRestrict _ (maximalAdicCompletionMixedPairMap R M) <| by
    intro m
    ext i
    change LocalizedModule.mk (1 ⊗ₜ[R] m) 1 =
      IsLocalizedModule.map (Submonoid.powers (generator R i))
        (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i)) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (generator R i))
          (Rhat R ⊗[R] M))
        (TensorProduct.mk R (Rhat R) M 1) (LocalizedModule.mk m 1)
    symm
    exact IsLocalizedModule.map_LocalizedModules
      (Submonoid.powers (generator R i))
      (TensorProduct.mk R (Rhat R) M 1) m 1

omit [IsNoetherianRing R] in
@[simp]
theorem maximalAdicCompletionMixedEqualizerMap_completion
    (m : M) :
    (maximalAdicCompletionMixedEqualizerMap R M m).val.1 = 1 ⊗ₜ[R] m :=
  rfl

omit [IsNoetherianRing R] in
@[simp]
theorem maximalAdicCompletionMixedEqualizerMap_localization
    (m : M) (i : GeneratorIndex R) :
    (maximalAdicCompletionMixedEqualizerMap R M m).val.2 i =
      LocalizedModule.mk m 1 :=
  rfl

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem localizedMap_mkLinearMap
    {N : Type w} [AddCommGroup N] [Module R N]
    (P : Submonoid R) (g : M →ₗ[R] N) (m : M) :
    LocalizedModule.map P g (LocalizedModule.mkLinearMap P M m) =
      LocalizedModule.mkLinearMap P N (g m) :=
  LocalizedModule.map_mk P g m 1

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem localizedMap_cechι
    {N : Type w} [AddCommGroup N] [Module R N]
    {r : ℕ} (f : Fin r → R) {s t : Finset (Fin r)} (h : s ⊆ t)
    (g : M →ₗ[R] N) (x : Cech.cechMod f M s) :
    LocalizedModule.map (Cech.cechSub f t) g (Cech.cechι f M h x) =
      Cech.cechι f N h (LocalizedModule.map (Cech.cechSub f s) g x) := by
  have hcomp :
      ((LocalizedModule.map (Cech.cechSub f t) g).restrictScalars R).comp (Cech.cechι f M h) =
        (Cech.cechι f N h).comp ((LocalizedModule.map (Cech.cechSub f s) g).restrictScalars R) := by
    apply IsLocalizedModule.ext (Cech.cechSub f s) (LocalizedModule.mkLinearMap _ M)
      (Cech.isUnit_algebraMap f N h (LocalizedModule.mkLinearMap _ N))
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Cech.cechι_mk,
      localizedMap_mkLinearMap]
  exact LinearMap.congr_fun hcomp x

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem localizedMap_cast_comp
    {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N']
    {P Q : Submonoid R} (h : P = Q) (g : M →ₗ[R] N) (e : N →ₗ[R] N')
    (y : N) (x : LocalizedModule P M)
    (hx : LocalizedModule.mkLinearMap P N y =
      IsLocalizedModule.map P (LocalizedModule.mkLinearMap P M)
        (LocalizedModule.mkLinearMap P N) g x) :
    LocalizedModule.mkLinearMap Q N' (e y) =
      LocalizedModule.map Q (e.comp g) (cast (congrArg (fun T ↦ LocalizedModule T M) h) x) := by
  subst Q
  change LocalizedModule.mkLinearMap P N' (e y) = LocalizedModule.map P (e.comp g) x
  induction x using LocalizedModule.induction_on with
  | _ m t =>
    rw [IsLocalizedModule.map_LocalizedModules] at hx
    simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk, LinearMap.comp_apply]
      using congrArg (LocalizedModule.map P e) hx

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem eq_of_localizedModule_cast
    {P Q : Submonoid R} (h : P = Q) (x : LocalizedModule P M) (m : M) :
    LocalizedModule.mkLinearMap Q M m =
      cast (congrArg (fun T ↦ LocalizedModule T M) h) x →
        LocalizedModule.mkLinearMap P M m = x := by
  subst Q
  exact id

/-- A module over a Noetherian local ring is the mixed equalizer of its
maximal-adic completion and its restrictions to the chosen principal cover
of the punctured spectrum. The existence of the preimage is formal gluing
for modules [Stacks Project, Tag 05EK](https://stacks.math.columbia.edu/tag/05EK). -/
noncomputable def maximalAdicCompletionMixedEqualizerEquiv :
    M ≃ₗ[R] LinearMap.eqLocus
      (maximalAdicCompletionMixedLeft R M)
      (maximalAdicCompletionMixedRight R M) :=
  LinearEquiv.ofBijective (maximalAdicCompletionMixedEqualizerMap R M) <| by
    let : Module.FaithfullyFlat R (Rhat R) :=
      IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal R
    let unit := TensorProduct.mk R (Rhat R) M 1
    have hunit : Function.Injective unit :=
      Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := Rhat R) M
    constructor
    · intro m m' hmm'
      exact hunit (congrArg (fun q ↦ q.val.1) hmm')
    · intro p
      let indices := Fintype.ofFinite (GeneratorIndex R)
      let r := @Fintype.card (GeneratorIndex R) indices
      let e : GeneratorIndex R ≃ Fin r := @Fintype.equivFin (GeneratorIndex R) indices
      let f := generator R ∘ e.symm
      have hspan : Ideal.span (Set.range f) = maximalIdeal R := by
        change Ideal.span (Set.range (generator R ∘ e.symm)) = _
        rw [e.symm.surjective.range_comp]
        change Ideal.span (Set.range (Subtype.val : GeneratorIndex R → R)) = _
        rw [Subtype.range_val]
        exact (maximalIdeal R).span_generators
      have hquot := AdicCompletion.quotientMap_bijective (maximalIdeal R)
        (maximalIdeal R).fg_of_isNoetherianRing
      have hexact := FormalGlueing.glueingComplex_exact R (Rhat R) f M
        (inferInstance : Module.Flat R (Rhat R)) (by
          generalize Ideal.span (Set.range f) = I at hspan ⊢
          subst I
          exact hquot)
      let j (s : {s : Finset (Fin r) // s.card = 1}) := (Finset.card_eq_one.mp s.property).choose
      have hj (s : {s : Finset (Fin r) // s.card = 1}) : s.val = {j s} :=
        (Finset.card_eq_one.mp s.property).choose_spec
      have hindex : Function.Surjective (fun s ↦ e.symm (j s)) := by
        intro i
        let s := FormalGlueing.singletonIndex (e i)
        have hi : j s = e i := Finset.singleton_inj.mp (hj s).symm
        exact ⟨s, (congrArg e.symm hi).trans (e.symm_apply_apply i)⟩
      have hP (s : {s : Finset (Fin r) // s.card = 1}) :
          Submonoid.powers (f (j s)) = Cech.cechSub f s.val := by
        simp only [Cech.cechSub, hj s, Finset.prod_singleton]
      let comm := TensorProduct.comm R (Rhat R) M
      let g := (TensorProduct.mk R M (Rhat R)).flip 1
      have hg : comm.toLinearMap.comp unit = g :=
        LinearMap.ext fun m ↦ TensorProduct.comm_tmul _ _ _ _ _
      let y := comm p.val.1
      let x : FormalGlueing.GlueingTerm f M 1 := fun s ↦
        cast (congrArg (fun P ↦ LocalizedModule P M) (hP s)) (p.val.2 (e.symm (j s)))
      have hcompat (s : {s : Finset (Fin r) // s.card = 1}) :
          LocalizedModule.mkLinearMap (Cech.cechSub f s.val) _ y =
            LocalizedModule.map (Cech.cechSub f s.val) g (x s) := by
        rw [← hg]
        exact localizedMap_cast_comp R M (hP s) unit comm.toLinearMap p.val.1 _
          (congrFun p.property (e.symm (j s)))
      have hβ : FormalGlueing.glueingBeta (Rhat R) f M (y, x) = 0 := by
        apply Prod.ext
        · exact funext fun s ↦ sub_eq_zero.mpr (hcompat s)
        · change -(FormalGlueing.glueingDifferential f M 1 x) = 0
          apply neg_eq_zero.mpr
          apply (FormalGlueing.glueingDifferential_eq_zero_iff f x).mpr
          intro i j
          have hginj : Function.Injective g := by
            rw [← hg]
            exact comm.injective.comp hunit
          apply LocalizedModule.map_injective (Cech.cechSub f {i, j}) g hginj
          simp only [localizedMap_cechι]
          rw [← hcompat (FormalGlueing.singletonIndex i),
            ← hcompat (FormalGlueing.singletonIndex j)]
          simp only [Cech.cechι_mk]
      obtain ⟨m, hm⟩ := (hexact.2 (y, x)).mp hβ
      refine ⟨m, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply comm.injective
        exact (LinearMap.congr_fun hg m).trans (congrArg Prod.fst hm)
      · funext i
        obtain ⟨s, rfl⟩ := hindex i
        exact eq_of_localizedModule_cast R M (hP s) (p.val.2 (e.symm (j s))) m
          (congrFun (congrArg Prod.snd hm) s)

/-- The mixed equalizer equivalence is the canonical completion/localization
pair, in a form convenient for downstream Hom and algebra descent. -/
@[simp]
theorem maximalAdicCompletionMixedEqualizerEquiv_apply (m : M) :
    (maximalAdicCompletionMixedEqualizerEquiv R M m :
      MaximalAdicCompletionMixedSource R M) =
      (1 ⊗ₜ[R] m, fun _ ↦ LocalizedModule.mk m 1) :=
  rfl

end MaximalAdic

end EtaleFundamentalGroups

end
