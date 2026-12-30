/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.LowerQCentralTermination
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # Lifting through a finite lower central tower -/

@[expose] public section

namespace JannsenWingberg.LowerQCentral

open scoped commutatorElement

variable {H : Type*} [Group H]

/-- The image of a lower `Q`-central term of a subgroup in the ambient group. -/
abbrev ambientTerm (W : Subgroup H) (Q j : ℕ) : Subgroup H := (term (G := W) Q j).map W.subtype

instance ambientTerm_normal (W : Subgroup H) [W.Normal] (Q j : ℕ) :
    (ambientTerm W Q j).Normal where
  conj_mem x hx g := by
    obtain ⟨w, hw, rfl⟩ := hx
    let e : W ≃* W := MulAut.conjNormal g
    refine ⟨e w, ?_, MulAut.conjNormal_apply g w⟩
    exact Subgroup.characteristic_iff_le_comap.mp (term_characteristic Q j) e hw

variable (W : Subgroup H) [W.Normal] (Q : ℕ)

variable [TopologicalSpace H]

/-- The continuous transition between two finite lower central quotient stages. -/
def ambientTransition {i j : ℕ} (h : i ≤ j) :
    H ⧸ ambientTerm W Q j →ₜ* H ⧸ ambientTerm W Q i :=
  { QuotientGroup.map _ _ (MonoidHom.id H) (Subgroup.map_mono (term_antitone Q h)) with
    continuous_toFun := (QuotientGroup.isQuotientMap_mk (ambientTerm W Q j)).continuous_iff.mpr
      (QuotientGroup.continuous_mk (N := ambientTerm W Q i)) }

@[simp] theorem ambientTransition_mk {i j : ℕ} (h : i ≤ j) (x : H) :
    ambientTransition W Q h (QuotientGroup.mk' (ambientTerm W Q j) x) =
      QuotientGroup.mk' (ambientTerm W Q i) x := rfl

/-- The kernel of the ambient transition is the corresponding quotient of wild terms. -/
noncomputable def ambientTransitionKerEquiv {i j : ℕ} (h : i ≤ j) :
    term (G := W) Q i ⧸ (term (G := W) Q j).subgroupOf (term (G := W) Q i) ≃*
      (ambientTransition W Q h).toMonoidHom.ker := by
  let S := ambientTerm W Q
  let ι : term (G := W) Q i →* (H ⧸ S j) :=
    (QuotientGroup.mk' (S j)).comp (W.subtype.comp (term (G := W) Q i).subtype)
  have hKernel : ι.ker = (term (G := W) Q j).subgroupOf (term (G := W) Q i) := by
    ext x
    change ((x.val : H) : H ⧸ S j) = 1 ↔ x.val ∈ term (G := W) Q j
    rw [QuotientGroup.eq_one_iff (N := S j)]
    constructor
    · rintro ⟨w, hw, h'⟩
      exact (Subtype.ext h' : w = x.val) ▸ hw
    · exact fun hx => ⟨x.val, hx, rfl⟩
  have hRange : ι.range = (ambientTransition W Q h).toMonoidHom.ker := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (S j) z
    change (∃ y : term (G := W) Q i, ι y = QuotientGroup.mk' (S j) x) ↔
      (x : H ⧸ S i) = 1
    rw [QuotientGroup.eq_one_iff (N := S i)]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : QuotientGroup.mk' (S i) (y.val : H) = QuotientGroup.mk' (S i) x :=
        congrArg (ambientTransition W Q h) hy
      have hm : (y.val : H) ∈ S i := ⟨y.val, y.property, rfl⟩
      exact (QuotientGroup.eq_one_iff (N := S i) x).mp
        (hy'.symm.trans ((QuotientGroup.eq_one_iff (N := S i) _).mpr hm))
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hKernel.symm).trans
    ((QuotientGroup.quotientKerEquivRange ι).trans (MulEquiv.subgroupCongr hRange))

@[simp] theorem ambientTransitionKerEquiv_mk {i j : ℕ} (h : i ≤ j)
    (x : term (G := W) Q i) :
    (ambientTransitionKerEquiv W Q h (QuotientGroup.mk' _ x)).val =
      QuotientGroup.mk' (ambientTerm W Q j) (x.val : H) := rfl

/-- A transition spanning at most two noninitial wild layers has an abelian kernel. -/
theorem ambientTransitionKer_isMulCommutative {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ i + 2) : IsMulCommutative (ambientTransition W Q hij).toMonoidHom.ker := by
  let N := (term (G := W) Q j).subgroupOf (term (G := W) Q i)
  apply (ambientTransitionKerEquiv W Q hij).isMulCommutative.mp
  refine ⟨⟨?_⟩⟩
  intro a b
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N b
  apply (commutatorElement_eq_one_iff_mul_comm).mp
  rw [← map_commutatorElement (QuotientGroup.mk' N)]
  apply (QuotientGroup.eq_one_iff (N := N) _).mpr
  change ⁅(a : W), (b : W)⁆ ∈ term (G := W) Q j
  apply term_antitone Q hj
  exact commutator_term_one_term_le Q i
    (Subgroup.commutator_mem_commutator (term_antitone Q hi a.property) b.property)

/-- A transition spanning at most two lower central layers has kernel killed by `Q²`. -/
theorem ambientTransitionKer_pow_sq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ i + 2)
    (x : (ambientTransition W Q hij).toMonoidHom.ker) : x ^ (Q ^ 2) = 1 := by
  let e := ambientTransitionKerEquiv W Q hij
  let N := (term (G := W) Q j).subgroupOf (term (G := W) Q i)
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
  rw [← map_pow, ← map_pow, ← map_one e]
  apply congrArg e
  apply (QuotientGroup.eq_one_iff (N := N) _).mpr
  change (y : W) ^ (Q ^ 2) ∈ term (G := W) Q j
  rw [pow_two, pow_mul]
  exact term_antitone Q hj (pow_mem_term_succ Q (i + 1) (pow_mem_term_succ Q i y.property))

/-- The transition map is surjective on representatives in the original ambient group. -/
theorem ambientTransition_surjective {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (ambientTransition W Q h) := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (ambientTerm W Q i) x
  exact ⟨QuotientGroup.mk' (ambientTerm W Q j) y, rfl⟩

/-- The transition maps agree under composition. -/
theorem ambientTransition_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (ambientTransition W Q hij).comp (ambientTransition W Q hjk) =
      ambientTransition W Q (hij.trans hjk) := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (ambientTerm W Q k) x
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A first quotient epimorphism with a one-step lift extends to the whole finite group
when the two-step lifting property holds with the full prescribed wild image. -/
theorem exists_lift_of_twoStep [Finite H] {p : ℕ} [Fact p.Prime]
    (hW : IsPGroup p W) (hpQ : p ∣ Q) (P : Subgroup G) :
    let S := ambientTerm W Q
    let π (j : ℕ) := QuotientGroup.mk' (S j)
    let t {i j : ℕ} (h : i ≤ j) := ambientTransition W Q h
    ∀ (f : G →ₜ* H ⧸ S 1), Function.Surjective f → P.map f.toMonoidHom = W.map (π 1) →
    (∃ f' : G →ₜ* H ⧸ S 2, (t (by decide : 1 ≤ 2)).comp f' = f) →
    (∀ j, 1 ≤ j → ∀ (g : G →ₜ* H ⧸ S j), Function.Surjective g →
      P.map g.toMonoidHom = W.map (π j) →
      (∃ g' : G →ₜ* H ⧸ S (j + 1), (t (Nat.le_succ j)).comp g' = g) →
      ∃ g'' : G →ₜ* H ⧸ S (j + 2),
        (t (Nat.le_add_right j 2)).comp g'' = g ∧ Function.Surjective g'' ∧
          P.map g''.toMonoidHom = W.map (π (j + 2))) →
    ∃ F : G →ₜ* H, Function.Surjective F ∧ P.map F.toMonoidHom = W ∧
      (π 1).comp F.toMonoidHom = f.toMonoidHom := by
  intro S π t f hf hPf hNext hStep
  have hTower (j : ℕ) (hj : 1 ≤ j) : ∃ g : G →ₜ* H ⧸ S j,
      (t hj).comp g = f ∧ Function.Surjective g ∧ P.map g.toMonoidHom = W.map (π j) ∧
        ∃ g' : G →ₜ* H ⧸ S (j + 1), (t (Nat.le_succ j)).comp g' = g := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨f, ?_, hf, hPf, hNext⟩
      ext x
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (S 1) (f x)
      change t (le_refl 1) (f x) = f x
      rw [← hy]
      rfl
    | succ j hj ih =>
      obtain ⟨g, hgf, hg, hPg, hgnext⟩ := ih
      obtain ⟨g'', hback, hg'', hPg''⟩ := hStep j hj g hg hPg hgnext
      let s := t (Nat.le_succ (j + 1))
      let g' := s.comp g''
      have hh : (t (Nat.le_succ j)).comp g' = g := by
        change ((ambientTransition W Q (Nat.le_succ j)).comp
          (ambientTransition W Q (Nat.le_succ (j + 1)))).comp g'' = g
        rw [ambientTransition_comp]
        exact hback
      have hs : Function.Surjective s := ambientTransition_surjective W Q (Nat.le_succ (j + 1))
      refine ⟨g', ?_, hs.comp hg'', ?_, g'', rfl⟩
      · rw [← hgf, ← hh]
        change (t (hj.trans (Nat.le_succ j))).comp g' =
          ((ambientTransition W Q hj).comp (ambientTransition W Q (Nat.le_succ j))).comp g'
        rw [ambientTransition_comp]
      · change P.map (s.toMonoidHom.comp g''.toMonoidHom) = W.map (π (j + 1))
        rw [← Subgroup.map_map, hPg'', Subgroup.map_map]
        rfl
  obtain ⟨n, hn⟩ := exists_term_eq_bot hW hpQ
  let j := n + 1
  have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le n)
  have hbot : S j = ⊥ := by
    have hz : term (G := W) Q j = ⊥ := bot_unique ((term_succ_le Q n).trans_eq hn)
    change (term (G := W) Q j).map W.subtype = ⊥
    rw [hz, Subgroup.map_bot]
  obtain ⟨g, hgf, hg, hPg, _⟩ := hTower j hj
  let e : H ⧸ S j ≃* H := (QuotientGroup.quotientMulEquivOfEq hbot).trans
    QuotientGroup.quotientBot
  have he (x : H) : e (π j x) = x := rfl
  have hContinuous : Continuous e := (QuotientGroup.isQuotientMap_mk (S j)).continuous_iff.mpr
    (show Continuous (fun x : H => e (π j x)) by
      rw [show (fun x : H => e (π j x)) = id from funext he]
      exact continuous_id)
  let eC : H ⧸ S j →ₜ* H := ⟨e.toMonoidHom, hContinuous⟩
  refine ⟨eC.comp g, e.surjective.comp hg, ?_, ?_⟩
  · change P.map (e.toMonoidHom.comp g.toMonoidHom) = W
    rw [← Subgroup.map_map, hPg, Subgroup.map_map]
    have hId : e.toMonoidHom.comp (π j) = MonoidHom.id H := MonoidHom.ext he
    rw [hId, Subgroup.map_id]
  · ext x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (S j) (g x)
    change π 1 (e (g x)) = f x
    rw [← hy, he, ← ambientTransition_mk W Q hj y, hy]
    exact DFunLike.congr_fun hgf x

end JannsenWingberg.LowerQCentral
