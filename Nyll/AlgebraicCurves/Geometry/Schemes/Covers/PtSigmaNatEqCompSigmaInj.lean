/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.FibreH0RankEqPullback
public import Nyll.SchemeTheory.Morphisms.SigmaPullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.CoverFibreH0RankTensorPowEqEval
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Classification by the fibre Hilbert polynomial

The eventual section ranks determine a unique polynomial at each prime.
The rank cover shows this assignment is locally constant, and fibre
comparison makes it natural. The resulting partition is used as a coproduct
diagram, both for the classifier and for reconstructing its inverse.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra TopologicalSpace
open AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.HilbertStrata

/-- Polynomials indexing the strata. -/
abbrev Index := Polynomial ℚ

variable {R A B E : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing E]
  {X : Scheme.{u}}

/-- An embedded family over an affine test scheme. -/
structure Family (f : X ⟶ Spec (.of R)) (s : Spec (.of A) ⟶ Spec (.of R)) where
  /-- The total space of the family. -/
  Z : Scheme.{u}
  /-- The embedding into the pullback of the ambient scheme. -/
  i : Z ⟶ pullback f s
  /-- The embedding is closed. -/
  closed : IsClosedImmersion i
  /-- The family is flat over the test scheme. -/
  flat : Flat (i ≫ pullback.snd f s)
  /-- The family is locally of finite presentation over the test scheme. -/
  fp : LocallyOfFinitePresentation (i ≫ pullback.snd f s)

variable {f : X ⟶ Spec (.of R)} {s : Spec (.of A) ⟶ Spec (.of R)}
  {t : Spec (.of B) ⟶ Spec (.of R)} {r : Spec (.of E) ⟶ Spec (.of R)}

namespace Family

variable (F : Family f s)

/-- The structure morphism to the affine test scheme. -/
abbrev base := F.i ≫ pullback.snd f s

/-- The projection to the original ambient scheme. -/
abbrev ambient := F.i ≫ pullback.fst f s

/-- A Cartesian family map respecting the embedding in the fixed ambient scheme. -/
def Along (G : Family f t) (a : Spec (.of B) ⟶ Spec (.of A)) : Prop :=
  ∃ e : G.Z ⟶ F.Z, IsPullback e G.base F.base a ∧ e ≫ F.ambient = G.ambient

variable {F} {G : Family f t} {H : Family f r}
  {a : Spec (.of B) ⟶ Spec (.of A)} {b : Spec (.of E) ⟶ Spec (.of B)}

theorem Along.comp (h : F.Along G a) (k : G.Along H b) : F.Along H (b ≫ a) := by
  obtain ⟨e, he, ex⟩ := h
  obtain ⟨d, hd, dx⟩ := k
  exact ⟨d ≫ e, hd.paste_horiz he, by rw [Category.assoc, ex, dx]⟩

theorem Along.cancel (h : F.Along G a) (k : F.Along H (b ≫ a)) : G.Along H b := by
  obtain ⟨e, he, ex⟩ := h
  obtain ⟨d, hd, dx⟩ := k
  have w : d ≫ F.base = (H.base ≫ b) ≫ a := hd.w.trans (Category.assoc _ _ _).symm
  let v := he.lift d (H.base ≫ b) w
  have ve : v ≫ e = d := he.lift_fst _ _ _
  refine ⟨v, IsPullback.of_right ?_ (he.lift_snd _ _ _) he, ?_⟩
  · rw [ve]
    exact hd
  · rw [← ex, ← Category.assoc, ve, dx]

variable (F)

/-- Restriction is given by the usual pullback of the closed immersion. -/
theorem restrict (a : Spec (.of B) ⟶ Spec (.of A)) :
    ∃ G : Family f (a ≫ s), F.Along G a := by
  let u : SchemeHomOver (a ≫ s) s := ⟨a, rfl⟩
  let j := RelPicard.baseChangeSnd f u
  have cart := IsPullback.of_hasPullback F.i j
  have outer := cart.paste_vert (RelPicard.isPullback_baseChangeSnd f u)
  refine ⟨⟨_, pullback.snd F.i j,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) cart F.closed,
    MorphismProperty.of_isPullback (P := @Flat) outer F.flat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) outer F.fp⟩,
    pullback.fst F.i j, outer, ?_⟩
  change pullback.fst F.i j ≫ F.i ≫ pullback.fst f s =
    pullback.snd F.i j ≫ pullback.fst f (a ≫ s)
  rw [← Category.assoc, cart.w, Category.assoc, RelPicard.baseChangeSnd_over_curve]

variable (L : X.Modules)

/-- Dimension of the sections of the given tensor power on a geometric fibre. -/
abbrev rank {k : Type u} [Field k] (φ : A →+* k) (n : ℕ) : ℚ :=
  (Scheme.Modules.geomFibreH0Finrank F.base
    (((Scheme.Modules.pullback F.ambient).obj L).tensorPow n) k φ : ℕ)

/-- The polynomial gives the dimensions of sections in all large degrees. -/
def Computes {k : Type u} [Field k] (φ : A →+* k) (P : Index) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, F.rank L φ n = P.eval (n : ℚ)

/-- One polynomial computes the ranks on all geometric fibres. -/
def Constant (P : Index) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (φ : A →+* k), F.Computes L φ P

/-- The polynomial computes the ranks at every geometric lift of a given prime. -/
def AtPrime (x : Spec (.of A)) (P : Index) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (φ : A →+* k), RingHom.ker φ = x.asIdeal →
    F.Computes L φ P

theorem atPrime_unique {x : Spec (.of A)} {P Q : Index}
    (p : F.AtPrime L x P) (q : F.AtPrime L x Q) : P = Q := by
  have : x.asIdeal.IsPrime := (show PrimeSpectrum A from x).isPrime
  let K := x.asIdeal.ResidueField
  let i := algebraMap K (AlgebraicClosure K)
  let z := i.comp (algebraMap A K)
  have ker : RingHom.ker z = x.asIdeal := by
    refine Eq.trans ?_ (Ideal.ker_algebraMap_residueField x.asIdeal)
    ext a
    change i (algebraMap A K a) = 0 ↔ algebraMap A K a = 0
    exact map_eq_zero_iff i i.injective
  obtain ⟨m, hm⟩ := p _ z ker
  obtain ⟨n, hn⟩ := q _ z ker
  let g : ℕ → ℚ := fun d => ((max m n + d : ℕ) : ℚ)
  have inj : Function.Injective g :=
    fun _ _ h => Nat.add_left_cancel ((Nat.cast_injective (R := ℚ)) h)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨d, rfl⟩
  exact (hm _ ((le_max_left m n).trans (Nat.le_add_right _ d))).symm.trans
    (hn _ ((le_max_right m n).trans (Nat.le_add_right _ d)))

theorem transport {F : Family f s} (h : F.Along G a) (x : Spec (.of B)) {P : Index}
    (hp : F.AtPrime L (a x) P) : G.AtPrime L x P := by
  let ψ := (Spec.preimage a).hom
  have ah : Spec.map (CommRingCat.ofHom ψ) = a := Spec.map_preimage a
  obtain ⟨e, he, hov⟩ := h
  rw [← ah] at he hp
  intro k _ _ φ hx
  have ker : RingHom.ker (φ.comp ψ) =
      (Spec.map (CommRingCat.ofHom ψ) x).asIdeal := by
    rw [← RingHom.comap_ker, hx]
    rfl
  obtain ⟨N, hN⟩ := hp k _ ker
  let eq := (Scheme.Modules.pullbackComp e F.ambient).app L ≪≫
    (Scheme.Modules.pullbackCongr hov).app L
  refine ⟨N, fun n hn => Eq.trans ?_ (hN n hn)⟩
  apply congrArg (fun m : ℕ => (m : ℚ))
  exact Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback ψ F.base G.base e he _ _
    (Scheme.Modules.pullbackTensorPowIso e _ n ≪≫ Scheme.Modules.tensorPowMapIso eq n) k φ

theorem constant_iff (P : Index) :
    F.Constant L P ↔ ∀ x : Spec (.of A), F.AtPrime L x P := by
  refine ⟨fun h _ k _ _ φ _ => h k φ, fun h k _ _ φ => ?_⟩
  exact h (show PrimeSpectrum A from ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩) k φ rfl

private theorem powers {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ) :
    M.tensorPow n = M.iteratedRightTensor n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun N => N ⊗ M) ih

theorem labels (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ l : Spec (.of A) → Index, IsLocallyConstant l ∧
      ∀ x : Spec (.of A), F.AtPrime L x (l x) := by
  obtain ⟨I, _, g, span, poly, eval⟩ := exists_cover_geomFibreH0Finrank_tensorPow_eq_eval
    R f L line embed A s (Spec.preimage s).hom (Spec.map_preimage s).symm F.Z F.i
    F.closed F.flat F.fp
  have localPoly (i : I) (x : Spec (.of A)) (hx : x ∈ PrimeSpectrum.basicOpen (g i)) :
      F.AtPrime L x (poly i) := by
    intro k _ _ φ ker
    have unit : IsUnit (φ (g i)) := by
      apply isUnit_iff_ne_zero.mpr
      intro eq
      exact (PrimeSpectrum.mem_basicOpen _ _).mp hx
        (ker ▸ (show g i ∈ RingHom.ker φ from eq))
    obtain ⟨N, h⟩ := eval i k φ unit
    refine ⟨N, fun d hd => ?_⟩
    unfold rank
    rw [powers]
    exact h d hd
  have hit (x : Spec (.of A)) : ∃ i, x ∈ PrimeSpectrum.basicOpen (g i) := by
    have all : (⨆ i, PrimeSpectrum.basicOpen (g i)) = ⊤ :=
      PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr span
    exact Opens.mem_iSup.mp (show x ∈ ⨆ i, PrimeSpectrum.basicOpen (g i) by rw [all]; trivial)
  choose index mem using hit
  let label := fun x => poly (index x)
  have valid (x : Spec (.of A)) : F.AtPrime L x (label x) := localPoly _ x (mem x)
  refine ⟨label, IsLocallyConstant.iff_isOpen_fiber.mpr ?_, valid⟩
  intro P
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨_, ?_, (PrimeSpectrum.basicOpen (g (index x))).isOpen, mem x⟩
  intro y hy
  exact (F.atPrime_unique L (valid y) (localPoly _ y hy)).trans hx

end Family


/-- A clopen decomposition of an affine test scheme. Empty fibres are allowed. -/
structure Partition (A : Type u) [CommRing A] where
  /-- The open stratum of a given polynomial. -/
  U : Index → (Spec (.of A)).Opens
  /-- Each stratum is also closed. -/
  closed : ∀ P, IsClosed (U P : Set (Spec (.of A)))
  /-- Distinct indices give disjoint strata. -/
  separate : ∀ P Q, P ≠ Q → Disjoint (U P) (U Q)
  /-- The strata cover the test scheme. -/
  cover : (⨆ P, U P) = ⊤

namespace Partition

variable (D : Partition A)

theorem affine (P : Index) : IsAffineOpen (D.U P) := by
  have h : IsClopen (D.U P : Set (Spec (.of A))) := ⟨D.closed P, (D.U P).isOpen⟩
  obtain ⟨e, _, eq⟩ := PrimeSpectrum.isClopen_iff.mp h
  have ident : D.U P = PrimeSpectrum.basicOpen e := SetLike.coe_injective eq
  rw [ident, ← basicOpen_eq_of_affine]
  exact (isAffineOpen_top _).basicOpen _

/-- The coordinate ring of a stratum. -/
abbrev ring (P : Index) := ↥(Γ(Spec (.of A), D.U P))

/-- The inclusion of the affine stratum in the test scheme. -/
abbrev j (P : Index) : Spec (.of (D.ring P)) ⟶ Spec (.of A) := (D.affine P).fromSpec

theorem member (P : Index) (x : Spec (.of (D.ring P))) : D.j P x ∈ D.U P := by
  exact ((D.affine P).opensRange_fromSpec.le) (show D.j P x ∈ (D.j P).opensRange from ⟨x, rfl⟩)

theorem iso : IsIso (Sigma.desc D.j) := by
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ D.j)).mp
  refine nonempty_isColimit_cofanMk_of D.j ?_ ?_
  · exact (iSup_congr fun P => (D.affine P).opensRange_fromSpec).trans D.cover
  · intro P Q ne
    change Disjoint (D.j P).opensRange (D.j Q).opensRange
    rw [show (D.j P).opensRange = D.U P from (D.affine P).opensRange_fromSpec,
      show (D.j Q).opensRange = D.U Q from (D.affine Q).opensRange_fromSpec]
    exact D.separate P Q ne

theorem ext {Y : Scheme.{u}} {u v : Spec (.of A) ⟶ Y}
    (h : ∀ P, D.j P ≫ u = D.j P ≫ v) : u = v := by
  have := D.iso
  apply (cancel_epi (Sigma.desc D.j)).mp
  apply Sigma.hom_ext
  intro P
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, h]

theorem glue {Y : Scheme.{u}} (leg : ∀ P, Spec (.of (D.ring P)) ⟶ Y) :
    ∃ u : Spec (.of A) ⟶ Y, ∀ P, D.j P ≫ u = leg P := by
  have := D.iso
  refine ⟨inv (Sigma.desc D.j) ≫ Sigma.desc leg, fun P => ?_⟩
  rw [← Sigma.ι_comp_desc D.j P, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

end Partition

variable {L : X.Modules}

/-- The partition by fibre polynomial is characterized on all geometric points. -/
theorem stratify (F : Family f s) (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ D : Partition A, ∀ P x, x ∈ D.U P ↔ F.AtPrime L x P := by
  obtain ⟨label, lc, test⟩ := F.labels L line embed
  let U (P : Index) : (Spec (.of A)).Opens :=
    ⟨{x | label x = P}, IsLocallyConstant.iff_isOpen_fiber.mp lc P⟩
  have disjoint (P Q : Index) (ne : P ≠ Q) : Disjoint (U P) (U Q) :=
    Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun _ h k =>
      ne ((show label _ = P from h).symm.trans k))
  have cover : (⨆ P, U P) = ⊤ :=
    top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨label x, rfl⟩
  refine ⟨⟨U, lc.isClosed_fiber, disjoint, cover⟩, fun P x => ?_⟩
  change label x = P ↔ _
  exact ⟨fun eq => eq ▸ test x, fun h => F.atPrime_unique L (test x) h⟩

variable {C : Index → Scheme.{u}} {π : ∀ P, C P ⟶ Spec (.of R)}

/-- The natural classifying maps for the fixed polynomial problems. -/
structure Pieces (f : X ⟶ Spec (.of R)) (L : X.Modules)
    {C : Index → Scheme.{u}} (π : ∀ P, C P ⟶ Spec (.of R)) where
  /-- The classifying point of a family with fixed Hilbert polynomial. -/
  point : ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
    (P : Index) (F : Family f s), F.Constant L P → SchemeHomOver s (π P)
  /-- The classifying point commutes with base change. -/
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B]
    {s : Spec (.of A) ⟶ Spec (.of R)} {t : Spec (.of B) ⟶ Spec (.of R)}
    (P : Index) (F : Family f s) (G : Family f t)
    (u : SchemeHomOver t s) (_ : F.Along G u.val)
    (h : F.Constant L P) (k : G.Constant L P),
    (point P G k).val = u.val ≫ (point P F h).val

/-- The resulting map to the coproduct, with both its defining properties. -/
structure Classifier (M : Pieces f L π) where
  /-- The point of the coproduct classifying the family. -/
  point : ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)},
    Family f s → SchemeHomOver s (Sigma.desc π)
  /-- Classification commutes with base change. -/
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B]
    {s : Spec (.of A) ⟶ Spec (.of R)} {t : Spec (.of B) ⟶ Spec (.of R)}
    (F : Family f s) (G : Family f t) (u : SchemeHomOver t s), F.Along G u.val →
    (point G).val = u.val ≫ (point F).val
  /-- A family of constant polynomial factors through the corresponding summand. -/
  fixed : ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
    (P : Index) (F : Family f s) (h : F.Constant L P),
    (point F).val = (M.point P F h).val ≫ Sigma.ι C P

variable (M : Pieces f L π)

/-- Test a classifier on every base change with constant polynomial. -/
def Universal (F : Family f s) (p : SchemeHomOver s (Sigma.desc π)) : Prop :=
  ∀ {B : Type u} [CommRing B] {t : Spec (.of B) ⟶ Spec (.of R)}
    (G : Family f t) (u : SchemeHomOver t s) (_ : F.Along G u.val)
    (P : Index) (h : G.Constant L P),
    u.val ≫ p.val = (M.point P G h).val ≫ Sigma.ι C P

theorem existsUniversal (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f) (F : Family f s) :
    ∃ p : SchemeHomOver s (Sigma.desc π), Universal M F p := by
  obtain ⟨D, spec⟩ := stratify F line embed
  choose piece cart using fun P => F.restrict (D.j P)
  have const (P : Index) : (piece P).Constant L P :=
    ((piece P).constant_iff L P).mpr fun x =>
      Family.transport L (cart P) x ((spec P _).mp (D.member P x))
  let leg (P : Index) := (M.point P (piece P) (const P)).val ≫ Sigma.ι C P
  obtain ⟨p, hp⟩ := D.glue leg
  have hov : p ≫ Sigma.desc π = s := by
    apply D.ext
    intro P
    rw [← Category.assoc, hp]
    unfold leg
    rw [Category.assoc, Sigma.ι_comp_desc]
    exact (M.point P (piece P) (const P)).property
  refine ⟨⟨p, hov⟩, ?_⟩
  intro B _ t G u h P k
  have sub : Set.range u.val ⊆ Set.range (D.j P) := by
    rintro _ ⟨x, rfl⟩
    change u.val x ∈ (D.j P).opensRange
    rw [show (D.j P).opensRange = D.U P from (D.affine P).opensRange_fromSpec]
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp
      (show u.val x ∈ ⨆ Q, D.U Q by rw [D.cover]; trivial)
    have tr := Family.transport L h x ((spec Q _).mp hQ)
    have eq : Q = P := G.atPrime_unique L tr ((G.constant_iff L P).mp k x)
    exact eq ▸ hQ
  let v := IsOpenImmersion.lift (D.j P) u.val sub
  have fac : v ≫ D.j P = u.val := IsOpenImmersion.lift_fac _ _ _
  let w : SchemeHomOver t (D.j P ≫ s) :=
    ⟨v, by rw [← Category.assoc, fac, u.property]⟩
  have rest : (piece P).Along G v := (cart P).cancel (by rw [fac]; exact h)
  change u.val ≫ p = _
  rw [M.natural P (piece P) G w rest (const P) k, Category.assoc]
  change u.val ≫ p = v ≫ leg P
  rw [← fac, Category.assoc, hp]

theorem uniqueUniversal (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f) (F : Family f s)
    {p q : SchemeHomOver s (Sigma.desc π)} (hp : Universal M F p) (hq : Universal M F q) :
    p.val = q.val := by
  obtain ⟨D, spec⟩ := stratify F line embed
  apply D.ext
  intro P
  obtain ⟨G, k⟩ := F.restrict (D.j P)
  have h : G.Constant L P := (G.constant_iff L P).mpr fun x =>
    Family.transport L k x ((spec P _).mp (D.member P x))
  let u : SchemeHomOver (D.j P ≫ s) s := ⟨D.j P, rfl⟩
  exact (hp G u k P h).trans (hq G u k P h).symm

end AlgebraicGeometry.HilbertStrata

open AlgebraicGeometry.HilbertStrata

namespace AlgebraicGeometry

theorem exists_pt_sigma_nat_and_eq_comp_sigmaInj_of_forall_represents_hilbertPolynomial_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f)
    {C : Index → Scheme.{u}} {π : ∀ P, C P ⟶ Spec (.of R)}
    (M : Pieces f L π) : Nonempty (Classifier M) := by
  let point {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
      (F : Family f s) := (existsUniversal M line embed F).choose
  have spec {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
      (F : Family f s) : Universal M F (point F) := (existsUniversal M line embed F).choose_spec
  refine ⟨⟨@point, ?_, ?_⟩⟩
  · intro A B _ _ s t F G u h
    let q : SchemeHomOver t (Sigma.desc π) :=
      ⟨u.val ≫ (point F).val, by rw [Category.assoc, (point F).property, u.property]⟩
    refine uniqueUniversal M line embed G (q := q) (spec G) ?_
    intro D _ r H v k P c
    let w : SchemeHomOver r s := ⟨v.val ≫ u.val,
      by rw [Category.assoc, u.property, v.property]⟩
    exact (Category.assoc v.val u.val (point F).val).symm.trans (spec F H w (h.comp k) P c)
  · intro A _ s P F h
    have id : F.Along F (𝟙 _) :=
      ⟨𝟙 _, IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩,
        Category.id_comp _⟩
    exact (Category.id_comp _).symm.trans (spec F F ⟨𝟙 _, Category.id_comp _⟩ id P h)

end AlgebraicGeometry

end
