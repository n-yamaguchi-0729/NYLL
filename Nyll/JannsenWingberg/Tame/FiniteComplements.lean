/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy of complements

The transversal classes in the Schur–Zassenhaus proof recover all complements of an
abelian normal subgroup of coprime order and index. Their transitive action gives
conjugators in the original normal subgroup. Applying this to the center of a
finite normal p-group gives conjugacy of its complements.
-/

public section

open scoped Pointwise

namespace JannsenWingberg

universe u

open MulAction Subgroup

private theorem complement_eq_stabilizer {G : Type*} [Group G]
    {N C : Subgroup G} [N.Normal] [IsMulCommutative N] [N.FiniteIndex]
    (hN : (Nat.card N).Coprime N.index) (hC : N.IsComplement' C) :
    let t : N.LeftTransversal := ⟨(C : Set G), hC.symm⟩
    let a : N.QuotientDiff := Quotient.mk'' t
    C = MulAction.stabilizer G a := by
  intro t a
  let S := MulAction.stabilizer G a
  have hCS : C ≤ S := by
    intro g hg
    change g • a = a
    have ht : MulOpposite.op (g⁻¹) • t = t := by
      apply Subtype.ext
      change MulOpposite.op (g⁻¹) • (C : Set G) = (C : Set G)
      ext x
      constructor
      · rintro ⟨c, hc, rfl⟩
        change c * g⁻¹ ∈ C
        exact C.mul_mem hc (C.inv_mem hg)
      · intro hx
        refine ⟨x * g, C.mul_mem hx hg, ?_⟩
        change (x * g) * g⁻¹ = x
        rw [mul_assoc, mul_inv_cancel, mul_one]
    change (Quotient.mk'' (MulOpposite.op (g⁻¹) • t) : N.QuotientDiff) = Quotient.mk'' t
    exact congrArg Quotient.mk'' ht
  have hS : N.IsComplement' S := Subgroup.isComplement'_stabilizer_of_coprime hN
  apply le_antisymm hCS
  intro g hg
  obtain ⟨⟨n, c⟩, rfl⟩ := hC.2 g
  have hnS : (n : G) ∈ S := by
    have hn := S.mul_mem hg (S.inv_mem (hCS c.property))
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hn
  have hn : (n : G) = 1 := Subgroup.disjoint_def.mp hS.disjoint n.property hnS
  change (n : G) * (c : G) ∈ C
  rw [hn, one_mul]
  exact c.property

/-- Two complements of a finite abelian normal Hall subgroup are conjugate by an element of it. -/
private theorem abelian_complements_conjugate {G : Type*} [Group G]
    {N C D : Subgroup G} [N.Normal] [IsMulCommutative N] [N.FiniteIndex]
    (hN : (Nat.card N).Coprime N.index) (hC : N.IsComplement' C) (hD : N.IsComplement' D) :
    ∃ g : N, C.map (MulAut.conj (g : G)).toMonoidHom = D := by
  let a : N.QuotientDiff := Quotient.mk'' (⟨(C : Set G), hC.symm⟩ : N.LeftTransversal)
  let b : N.QuotientDiff := Quotient.mk'' (⟨(D : Set G), hD.symm⟩ : N.LeftTransversal)
  obtain ⟨g, hg⟩ := Subgroup.exists_smul_eq hN a b
  have hCa : C = MulAction.stabilizer G a := complement_eq_stabilizer hN hC
  have hDb : D = MulAction.stabilizer G b := complement_eq_stabilizer hN hD
  have hg' : (g : G) • a = b := hg
  exact ⟨g, by rw [hCa, hDb, ← hg', MulAction.stabilizer_smul_eq_stabilizer_map_conj]⟩

private theorem isComplement_map_of_ker_le {G H : Type*} [Group G] [Group H]
    {N C : Subgroup G} (hC : N.IsComplement' C) (f : G →* H)
    (hf : Function.Surjective f) (hker : f.ker ≤ N) :
    (N.map f).IsComplement' (C.map f) := by
  have hd : Disjoint (N.map f) (C.map f) := by
    rw [Subgroup.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hmem : y * x⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
    have hyN : y ∈ N := by
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using N.mul_mem (hker hmem) hx
    rw [← hxy, Subgroup.disjoint_def.mp hC.disjoint hyN hy, map_one]
  refine ⟨mul_injective_of_disjoint hd, ?_⟩
  intro z
  obtain ⟨g, rfl⟩ := hf z
  obtain ⟨⟨x, y⟩, rfl⟩ := hC.2 g
  exact ⟨⟨⟨f x, ⟨x, x.property, rfl⟩⟩, ⟨f y, ⟨y, y.property, rfl⟩⟩⟩,
    (map_mul f _ _).symm⟩

private theorem map_conj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (C : Subgroup G) (g : G) :
    (C.map (MulAut.conj g).toMonoidHom).map f =
      (C.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  change f (g * x * g⁻¹) = f g * f x * (f g)⁻¹
  rw [map_mul, map_mul, map_inv]

private theorem map_conj_mul {G : Type*} [Group G] (C : Subgroup G) (g h : G) :
    C.map (MulAut.conj (g * h)).toMonoidHom =
      (C.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  change (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

private theorem isComplement_subgroupOf_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) {N C : Subgroup G} (hker : f.ker ≤ N)
    (hC : N.IsComplement' C) :
    let J := (C.map f).comap f
    (f.ker.subgroupOf J).IsComplement' (C.subgroupOf J) := by
  intro J
  have hd : Disjoint (f.ker.subgroupOf J) (C.subgroupOf J) := by
    rw [Subgroup.disjoint_def]
    intro x hx hc
    exact Subtype.ext (Subgroup.disjoint_def.mp hC.disjoint (hker hx) hc)
  refine ⟨mul_injective_of_disjoint hd, ?_⟩
  intro x
  obtain ⟨c, hc, heq⟩ := x.property
  have hcJ : c ∈ J := ⟨c, hc, rfl⟩
  have hmem : (x : G) * c⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  refine ⟨⟨⟨⟨(x : G) * c⁻¹, J.mul_mem x.property (J.inv_mem hcJ)⟩, hmem⟩,
    ⟨⟨c, hcJ⟩, hc⟩⟩, Subtype.ext ?_⟩
  change (x : G) * c⁻¹ * c = (x : G)
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem pGroup_complements_conjugate_aux {p n : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [Finite G] (hG : Nat.card G = n)
    {N C D : Subgroup G} [N.Normal] (hp : IsPGroup p N)
    (hN : (Nat.card N).Coprime N.index) (hC : N.IsComplement' C) (hD : N.IsComplement' D) :
    ∃ g : N, C.map (MulAut.conj (g : G)).toMonoidHom = D := by
  revert G
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hG N C D _ hp hN hC hD
    obtain hbot | hnontriv := N.bot_or_nontrivial
    · subst N
      rw [isComplement'_bot_left] at hC hD
      exact ⟨1, by rw [hC, hD, Subgroup.map_top, MonoidHom.range_eq_top.mpr
        (MulAut.conj (1 : G)).surjective]⟩
    let _ : Nontrivial N := hnontriv
    let Z := (Subgroup.center N).map N.subtype
    let _ : Z.Normal := inferInstanceAs (((Subgroup.center N).map N.subtype).Normal)
    let f := QuotientGroup.mk' Z
    have hf : Function.Surjective f := Quotient.mk''_surjective
    have hker : f.ker = Z := QuotientGroup.ker_mk' Z
    have hZN : Z ≤ N := Subgroup.map_subtype_le _
    have hfN : f.ker ≤ N := by rw [hker]; exact hZN
    have hZ : Z ≠ ⊥ := by
      change (Subgroup.center N).map N.subtype ≠ ⊥
      intro h
      exact (hp.bot_lt_center).ne' (Subgroup.map_subtype_inj.mp (h.trans (Subgroup.map_bot _).symm))
    have hsmall : Nat.card (G ⧸ Z) < n := by
      rw [← hG, ← Z.index_eq_card, ← Z.index_mul_card]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        (Z.one_lt_card_iff_ne_bot.mpr hZ)
    let _ : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
    have hp' : IsPGroup p (N.map f) :=
      hp.of_surjective (f.subgroupMap N) (f.subgroupMap_surjective N)
    have hN' : (Nat.card (N.map f)).Coprime (N.map f).index := by
      rw [N.index_map_eq hf hfN]
      exact hN.coprime_dvd_left (N.card_map_dvd f)
    obtain ⟨gbar, hgbar⟩ := ih _ hsmall (G := G ⧸ Z) rfl hp' hN'
      (isComplement_map_of_ker_le hC f hf hfN) (isComplement_map_of_ker_le hD f hf hfN)
    obtain ⟨g, hgN, hg⟩ := gbar.property
    let C' := C.map (MulAut.conj g).toMonoidHom
    have hC' : N.IsComplement' C' := by
      have h := isComplement_map_of_ker_le hC (MulAut.conj g).toMonoidHom
        (MulAut.conj g).surjective (by
          rw [MonoidHom.ker_eq_bot _ (MulAut.conj g).injective]
          exact bot_le)
      have hconj : N.map (MulAut.conj g).toMonoidHom = N := Subgroup.Normal.map_conj_eq N g
      rw [hconj] at h
      exact h
    have hmap : C'.map f = D.map f := by
      rw [show C'.map f = (C.map f).map (MulAut.conj (f g)).toMonoidHom from map_conj f C g,
        hg, hgbar]
    let J := (D.map f).comap f
    have hDJ : D ≤ J := fun x hx ↦ ⟨x, hx, rfl⟩
    have hCJ : C' ≤ J := by
      intro x hx
      change f x ∈ D.map f
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    have hZJ : f.ker ≤ J := by
      intro x hx
      change f x ∈ D.map f
      rw [MonoidHom.mem_ker.mp hx]
      exact (D.map f).one_mem
    let ZJ := f.ker.subgroupOf J
    let _ : ZJ.Normal := inferInstanceAs ((f.ker.comap J.subtype).Normal)
    let _ : IsMulCommutative Z := inferInstanceAs
      (IsMulCommutative ((Subgroup.center N).map N.subtype))
    let _ : IsMulCommutative f.ker := by rw [hker]; infer_instance
    let _ : IsMulCommutative ZJ := f.ker.comap_injective_isMulCommutative J.subtype_injective
    have hDJcomp : ZJ.IsComplement' (D.subgroupOf J) := isComplement_subgroupOf_comap f hfN hD
    have hCJcomp : ZJ.IsComplement' (C'.subgroupOf J) := by
      have hh := isComplement_subgroupOf_comap f hfN hC'
      dsimp only at hh
      rw [hmap] at hh
      exact hh
    have hZJcop : (Nat.card ZJ).Coprime ZJ.index := by
      rw [hDJcomp.symm.index_eq_card,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZJ).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDJ).toEquiv,
        ← hD.symm.index_eq_card]
      exact hN.coprime_dvd_left (Subgroup.card_dvd_of_le hfN)
    obtain ⟨z, hz⟩ := abelian_complements_conjugate hZJcop hCJcomp hDJcomp
    have hzN : ((z : J) : G) ∈ N := hfN z.property
    apply_fun Subgroup.map J.subtype at hz
    rw [map_conj, Subgroup.map_subgroupOf_eq_of_le hCJ,
      Subgroup.map_subgroupOf_eq_of_le hDJ] at hz
    exact ⟨⟨(z : J) * g, N.mul_mem hzN hgN⟩, (map_conj_mul C (z : J) g).trans hz⟩

/-- Two complements of a finite normal Hall p-subgroup are conjugate by an element of it. -/
theorem pGroup_complements_conjugate {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {N C D : Subgroup G} [N.Normal]
    (hp : IsPGroup p N) (hN : (Nat.card N).Coprime N.index)
    (hC : N.IsComplement' C) (hD : N.IsComplement' D) :
    ∃ g : N, C.map (MulAut.conj (g : G)).toMonoidHom = D :=
  pGroup_complements_conjugate_aux rfl hp hN hC hD

/-- If the kernel is a normal Hall p-subgroup of the inverse image of inertia, a complement
inside that inverse image has normalizer surjecting onto the full quotient. -/
theorem exists_complement_normalizer_surjective {p : ℕ} [Fact p.Prime]
    {G H : Type*} [Group G] [Finite G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (I : Subgroup G) [I.Normal] (hI : f.ker ≤ I) (hp : IsPGroup p f.ker)
    (hc : (Nat.card (f.ker.subgroupOf I)).Coprime (f.ker.subgroupOf I).index) :
    ∃ C : Subgroup I, (f.ker.subgroupOf I).IsComplement' C ∧
      Function.Surjective (f.comp (Subgroup.normalizer (C.map I.subtype)).subtype) := by
  let N := f.ker.subgroupOf I
  let _ : N.Normal := inferInstanceAs ((f.ker.comap I.subtype).Normal)
  have hpN : IsPGroup p N := hp.of_equiv (Subgroup.subgroupOfEquivOfLe hI).symm
  obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime hc
  refine ⟨C, hC, ?_⟩
  intro y
  obtain ⟨g, rfl⟩ := hf y
  let u := MulAut.conjNormal (H := I) g
  have hu : N.map u.toMonoidHom = N := by
    rw [Subgroup.map_equiv_eq_comap_symm']
    ext x
    change f ((u.symm x : I) : G) = 1 ↔ f (x : G) = 1
    rw [MulAut.conjNormal_symm_apply, map_mul, map_mul, map_inv]
    constructor
    · intro h
      have h' := congrArg (fun a => f g * a * (f g)⁻¹) h
      simpa [mul_assoc] using h'
    · intro h
      rw [h, mul_one, inv_mul_cancel]
  let D := C.map u.toMonoidHom
  have hD : N.IsComplement' D := by
    have h := isComplement_map_of_ker_le hC u.toMonoidHom u.surjective
      (by rw [MonoidHom.ker_eq_bot u.toMonoidHom u.injective]; exact bot_le)
    rw [hu] at h
    exact h
  obtain ⟨z, hz⟩ := pGroup_complements_conjugate hpN hc hD hC
  have hg : D.map I.subtype = (C.map I.subtype).map (MulAut.conj g).toMonoidHom := by
    change (C.map u.toMonoidHom).map I.subtype = _
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
  have hz' := congrArg (Subgroup.map I.subtype) hz
  rw [map_conj, hg, ← map_conj_mul] at hz'
  have hzg : ((z : I) : G) * g ∈ Subgroup.normalizer (C.map I.subtype) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mpr hz'
  refine ⟨⟨_, hzg⟩, ?_⟩
  change f (((z : I) : G) * g) = f g
  have hz₀ : f ((z : I) : G) = 1 := MonoidHom.mem_ker.mp z.property
  rw [map_mul, hz₀, one_mul]

/-- A marked conjugation relation lifts through a finite extension by a p-group whenever the
second marking belongs to a normal prime-to-p subgroup of the quotient. -/
theorem exists_finite_tame_markedLift {p q : ℕ} [Fact p.Prime]
    {G H : Type*} [Group G] [Finite G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (hp : IsPGroup p f.ker) (I : Subgroup H) [I.Normal] (hI : p.Coprime (Nat.card I))
    {s t : H} (ht : t ∈ I) (hst : s * t * s⁻¹ = t ^ q) :
    ∃ a b : G, f a = s ∧ f b = t ∧ a * b * a⁻¹ = b ^ q := by
  let K := I.comap f
  let _ : K.Normal := inferInstanceAs ((I.comap f).Normal)
  let N := f.ker.subgroupOf K
  have hNK : f.ker ≤ K := Subgroup.ker_le_comap f I
  let v : K →* I := (f.comp K.subtype).codRestrict I (fun x ↦ x.property)
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x, hx⟩ := hf (y : H)
    have hxK : x ∈ K := by
      change f x ∈ I
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
  have hker : v.ker = N := by
    ext x
    change v x = 1 ↔ f (x : G) = 1
    exact Subtype.ext_iff
  have hindex : N.index = Nat.card I := by
    rw [← hker, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective v hv).toEquiv
  have hpN : IsPGroup p N := hp.of_equiv (Subgroup.subgroupOfEquivOfLe hNK).symm
  obtain ⟨n, hn⟩ := hpN.exists_card_eq
  have hN : (Nat.card N).Coprime N.index := by
    rw [hn, hindex]
    exact hI.pow_left n
  obtain ⟨C, hC, hnorm⟩ := exists_complement_normalizer_surjective f hf K hNK hp hN
  let S := C.map K.subtype
  obtain ⟨a, ha⟩ := hnorm s
  obtain ⟨x, hx⟩ := hv ⟨t, ht⟩
  obtain ⟨⟨z, c⟩, hzc⟩ := hC.2 x
  let b : G := (c : K)
  have hb : f b = t := by
    have hz : v z = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [hker]
      exact z.property
    rw [← hzc] at hx
    change v ((z : K) * (c : K)) = _ at hx
    rw [map_mul, hz, one_mul] at hx
    exact congrArg Subtype.val hx
  have hbS : b ∈ S := ⟨c, c.property, rfl⟩
  have hinj : Set.InjOn f S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : v x = v y := Subtype.ext hxy
    have hz : x * y⁻¹ ∈ N := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hxy', mul_inv_cancel]
    exact congrArg K.subtype (mul_inv_eq_one.mp
      (Subgroup.disjoint_def.mp hC.disjoint hz (C.mul_mem hx (C.inv_mem hy))))
  have haS : (a : G) * b * (a : G)⁻¹ ∈ S :=
    (Subgroup.mem_normalizer_iff.mp a.property b).mp hbS
  refine ⟨a, b, ha, hb, hinj haS (S.pow_mem hbS q) ?_⟩
  change f (a : G) = s at ha
  rw [map_mul, map_mul, map_inv, map_pow, ha, hb, hst]

end JannsenWingberg
