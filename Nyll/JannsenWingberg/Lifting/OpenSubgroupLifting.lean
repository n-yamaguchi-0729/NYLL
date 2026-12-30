/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Group.Action.End
import Nyll.ProCGroups.WreathProducts

/-! # Finite p-kernel lifts on open subgroups -/

public section

namespace JannsenWingberg

open ProCGroups.WreathProducts

universe u

/-- Solvability of finite lifting problems with p-group kernel passes to open subgroups.
The lift is obtained by evaluating a lifted wreath-product map at the trivial right coset. -/
theorem exists_finite_pGroup_lift_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (p : ℕ) (V : OpenSubgroup G)
    (hG : ∀ {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
      [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
      (f : E →ₜ* H), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* H, ∃ s : G →ₜ* E, f.comp s = g)
    {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
    [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
    (f : E →ₜ* H) (hf : Function.Surjective f) (hP : IsPGroup p f.toMonoidHom.ker)
    (g : V →ₜ* H) : ∃ s : V →ₜ* E, f.comp s = g := by
  classical
  let L : Subgroup G := V
  let S := Quotient (QuotientGroup.rightRel L)
  let D := Equiv.Perm S
  let : Finite S :=
    Finite.of_equiv (G ⧸ L) (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Finite D := Finite.of_injective (fun d : D => (d : S → S))
    (fun _ _ h => Equiv.ext (congrFun h))
  let : MulAction G S := rightCosetMulAction L
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let b : S := Quotient.mk'' 1
  let r (x : S) : G := if x = b then 1 else Quotient.out x
  have hr (x : S) : Quotient.mk'' (r x) = x := by
    by_cases hx : x = b
    · simpa only [r, ite_eq_left hx] using hx.symm
    · simpa only [r, ite_eq_right hx] using Quotient.out_eq' x
  have hrb : r b = 1 := ite_eq_left rfl
  let k := rightQuotientSectionEmbedding (H := L) r hr
  have hk : Continuous k :=
    continuous_rightQuotientSectionEmbedding (H := L) V.isOpen' r hr
      continuous_of_discreteTopology
  let perm : G →* D := MulAction.toPermHom G S
  have hperm : Continuous perm := by
    rw [continuous_discrete_rng]
    intro d
    have hd : perm ⁻¹' {d} = ⋂ s : S, (fun x : G => x • s) ⁻¹' {d s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      refine ⟨fun h s => congrArg (fun w : D => w s) h, ?_⟩
      intro h
      apply Equiv.ext
      intro s
      exact h s
    rw [hd]
    apply isOpen_iInter_of_finite
    intro s
    have hc : Continuous (fun x : G => x • s) := by
      have h := continuous_rightCosetMulAction_inv_smul_of_open L V.isOpen' s
      have h' : Continuous (fun x : G => (x⁻¹)⁻¹ • s) := h.comp continuous_inv
      simpa only [inv_inv] using h'
    exact (isOpen_discrete _).preimage hc
  let WE := PermutationalWreathProduct E S D
  let WH := PermutationalWreathProduct H S D
  let : Finite WE := Finite.of_equiv ((S → E) × D) SemidirectProduct.equivProd.symm
  let : Finite WH := Finite.of_equiv ((S → H) × D) SemidirectProduct.equivProd.symm
  let : DiscreteTopology WE := DiscreteTopology.of_continuous_injective
    continuous_permutationalWreathProduct_equivProd SemidirectProduct.equivProd.injective
  let : DiscreteTopology WH := DiscreteTopology.of_continuous_injective
    continuous_permutationalWreathProduct_equivProd SemidirectProduct.equivProd.injective
  let m : PermutationalWreathProduct L S G →* WH :=
    SemidirectProduct.map (permutationalWreathProductMapFun g.toMonoidHom) perm (by
      intro x
      ext y s
      rfl)
  let η : G →ₜ* WH :=
    ⟨m.comp k, by
      apply continuous_induced_rng.2
      exact (continuous_pi fun s => g.continuous_toFun.comp
        ((continuous_permutationalWreathProduct_left_apply s).comp hk)).prodMk hperm⟩
  let w : WE →ₜ* WH := permutationalWreathProductMapLeftContinuous f
  have hw : Function.Surjective w :=
    permutationalWreathProductMapLeft_surjective f.toMonoidHom hf
  have hPw : IsPGroup p w.toMonoidHom.ker := by
    obtain ⟨n, hn⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
    refine isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨n, fun x => Subtype.ext ?_⟩
    have hx := MonoidHom.mem_ker.mp x.property
    have hright : (x : WE).right = 1 := congrArg (fun y : WH => y.right) hx
    have hleft (s : S) : f ((x : WE).left s) = 1 :=
      congrArg (fun y : WH => y.left s) hx
    have he : (x : WE) = SemidirectProduct.inl (x : WE).left :=
      SemidirectProduct.ext rfl hright
    change (x : WE) ^ (p ^ n) = 1
    rw [he, ← map_pow]
    have hl : (x : WE).left ^ (p ^ n) = 1 := by
      funext s
      exact congrArg Subtype.val (hn ⟨(x : WE).left s, MonoidHom.mem_ker.mpr (hleft s)⟩)
    rw [hl, map_one]
  obtain ⟨s, hs⟩ := hG w hw hPw η
  have hsright (x : G) : (s x).right = perm x :=
    congrArg (fun y : WH => y.right) (DFunLike.congr_fun hs x)
  let ev : V →ₜ* E :=
    { toFun := fun x => (s x).left b
      map_one' := congrArg (fun y : WE => y.left b) (map_one s)
      map_mul' := fun x y => by
        change (s ((x : G) * (y : G))).left b = (s x).left b * (s y).left b
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hsright]
        have hx : (perm (x : G))⁻¹ • b = b := by
          change (x : G)⁻¹ • (Quotient.mk'' (1 : G) : S) = Quotient.mk'' (1 : G)
          rw [rightCosetMulAction_mk_smul L (x : G)⁻¹ 1]
          apply Quotient.sound'
          rw [QuotientGroup.rightRel_apply]
          simpa only [inv_inv, one_mul] using L.inv_mem x.property
        rw [hx]
      continuous_toFun := (continuous_permutationalWreathProduct_left_apply b).comp
        (s.continuous_toFun.comp continuous_subtypeVal) }
  refine ⟨ev, ?_⟩
  ext x
  have h := congrArg (fun y : WH => y.left b) (DFunLike.congr_fun hs (x : G))
  change f ((s (x : G)).left b) = g ((k (x : G)).left b) at h
  rw [rightQuotientSectionEmbedding_left_basepoint_of_mem r hr hrb x.property] at h
  exact h

end JannsenWingberg
