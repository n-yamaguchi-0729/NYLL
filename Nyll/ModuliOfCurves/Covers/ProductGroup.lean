/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.DiagramGroup

/-!
# The fundamental group with an additional finite group of automorphisms

Every automorphism of the underlying fiber of a G-object has one group
label. The free object on the terminal object detects this label.
Naturality with respect to free objects on arbitrary generators proves
that the label is independent of the object and the fiber point.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory CategoryTheory.Limits

universe u v w

variable (G : Type u) [Group G] [Finite G] {C : Type w} [Category.{v} C]
  [HasFiniteCoproducts C] (F : C ⥤ FintypeCat.{u})

private theorem map_extend_unit {A : C} (X : SingleObj G ⥤ C)
    (f : A ⟶ X.obj (SingleObj.star G)) (x : F.obj A) :
    F.map ((extend X f).app (SingleObj.star G)) (F.map (copy G A 1) x) = F.map f x := by
  rw [map_copy_extend]
  change F.map (X.map (𝟙 (SingleObj.star G))) _ = _
  rw [X.map_id, F.map_id]
  rfl

private theorem shift_point {A : C} (g : G) (x : F.obj A) :
    F.map (shift G A g) (F.map (copy G A 1) x) = F.map (copy G A g) x := by
  have h : copy G A 1 ≫ shift G A g = copy G A g :=
    (copy_shift G A g 1).trans (congrArg (copy G A) (mul_one g))
  exact ConcreteCategory.congr_hom
    ((F.map_comp (copy G A 1) (shift G A g)).symm.trans (congrArg F.map h)) x

variable (σ : Aut (diagramFiber G F))

private theorem evaluate {A : C} (x y : F.obj A) (g : G)
    (h : σ.asIso.hom.app (free G A) (F.map (copy G A 1) x) = F.map (copy G A g) y)
    (X : SingleObj G ⥤ C) (f : A ⟶ X.obj (SingleObj.star G)) :
    σ.asIso.hom.app X (F.map f x) = F.map (X.map g) (F.map f y) := by
  have hn := ConcreteCategory.congr_hom (σ.asIso.hom.naturality (extend X f))
    (F.map (copy G A 1) x)
  change σ.asIso.hom.app X
    (F.map ((extend X f).app (SingleObj.star G)) (F.map (copy G A 1) x)) =
      F.map ((extend X f).app (SingleObj.star G))
        (σ.asIso.hom.app (free G A) (F.map (copy G A 1) x)) at hn
  rw [map_extend_unit, h, map_copy_extend] at hn
  exact hn

variable [HasTerminal C] [PreservesFiniteCoproducts F] [PreservesFiniteLimits F]

private abbrev terminalFiber : Unique (F.obj (⊤_ C)) := by
  let T := F ⋙ FintypeCat.incl
  let : PreservesFiniteLimits T := comp_preservesFiniteLimits F FintypeCat.incl
  exact (Types.isTerminalEquivUnique (T.obj (⊤_ C)))
    (IsTerminal.isTerminalObj T (⊤_ C) terminalIsTerminal)

omit [HasTerminal C] [PreservesFiniteLimits F] in
private theorem decompose (A : C) (x : F.obj A) :
    ∃ (g : G) (y : F.obj A),
      σ.asIso.hom.app (free G A) (F.map (copy G A 1) x) = F.map (copy G A g) y := by
  obtain ⟨⟨g, y⟩, hy⟩ := (copyEquiv G F A).surjective
    (σ.asIso.hom.app (free G A) (F.map (copy G A 1) x))
  exact ⟨g, y, hy.symm.trans (copyEquiv_apply G F A g y)⟩

private theorem detect (g : G) (x y : F.obj (⊤_ C))
    (h : σ.asIso.hom.app (free G (⊤_ C)) (F.map (copy G (⊤_ C) 1) x) =
      F.map (copy G (⊤_ C) g) y) (A : C) (a b : F.obj A) (k : G)
    (hk : σ.asIso.hom.app (free G A) (F.map (copy G A 1) a) = F.map (copy G A k) b) :
    k = g := by
  let : Unique (F.obj (⊤_ C)) := terminalFiber F
  let l := terminal.from A
  have hh := evaluate G F σ a b k hk (free G (⊤_ C)) (l ≫ copy G (⊤_ C) 1)
  change σ.asIso.hom.app (free G (⊤_ C)) (F.map (l ≫ copy G (⊤_ C) 1) a) =
    F.map (shift G (⊤_ C) k) (F.map (l ≫ copy G (⊤_ C) 1) b) at hh
  rw [F.map_comp l (copy G (⊤_ C) 1), FintypeCat.comp_apply, FintypeCat.comp_apply, shift_point,
    Subsingleton.elim (F.map l a) x, h] at hh
  have he : (⟨k, F.map l b⟩ : (_ : G) × (F.obj (⊤_ C) : Type u)) = ⟨g, y⟩ := by
    apply (copyEquiv G F (⊤_ C)).injective
    rw [copyEquiv_apply, copyEquiv_apply]
    exact hh.symm
  exact congrArg Sigma.fst he

theorem productAction_surjective : Function.Surjective (productAction G F) := by
  intro τ
  let t := (terminalFiber F).default
  obtain ⟨g, z, hz⟩ := decompose G F τ (⊤_ C) t
  refine ⟨(g, baseRestriction G F τ), ?_⟩
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rw [productAction_app]
  apply FintypeCat.hom_ext
  intro a
  let A := X.obj (SingleObj.star G)
  obtain ⟨k, b, hb⟩ := decompose G F τ A a
  have hk := detect G F τ g t z hz A a b k hb
  subst k
  have hc := evaluate G F τ a b g hb ((Functor.const (SingleObj G)).obj A) (𝟙 A)
  change τ.asIso.hom.app ((Functor.const (SingleObj G)).obj A) (F.map (𝟙 A) a) =
    F.map (𝟙 A) (F.map (𝟙 A) b) at hc
  rw [F.map_id, FintypeCat.id_apply, FintypeCat.id_apply, FintypeCat.id_apply] at hc
  have he := evaluate G F τ a b g hb X (𝟙 A)
  rw [F.map_id, FintypeCat.id_apply, FintypeCat.id_apply] at he
  rw [FintypeCat.comp_apply, baseRestriction_app, hc]
  exact he.symm

theorem productAction_injective : Function.Injective (productAction G F) := by
  rintro ⟨g, a⟩ ⟨h, b⟩ he
  have hab : a = b :=
    (baseRestriction_product G F g a).symm.trans
      ((congrArg (baseRestriction G F) he).trans (baseRestriction_product G F h b))
  subst b
  have ha : groupAction G F g = groupAction G F h :=
    mul_right_cancel (show groupAction G F g * baseAction G F a =
      groupAction G F h * baseAction G F a from he)
  let A := ⊤_ C
  let t := (terminalFiber F).default
  have hs := ConcreteCategory.congr_hom
    (congrArg (fun s : Aut (diagramFiber G F) => s.asIso.hom.app (free G A)) ha)
    (F.map (copy G A 1) t)
  change F.map (shift G A g) (F.map (copy G A 1) t) =
    F.map (shift G A h) (F.map (copy G A 1) t) at hs
  rw [shift_point, shift_point] at hs
  have hl : (⟨g, t⟩ : (_ : G) × (F.obj A : Type u)) = ⟨h, t⟩ := by
    apply (copyEquiv G F A).injective
    rw [copyEquiv_apply, copyEquiv_apply]
    exact hs
  exact Prod.ext (congrArg Sigma.fst hl) rfl

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The finite discrete group and the original fiber group give the whole
group of the equivariant fiber, including its topology. -/
def productGroup : G × Aut F ≃ₜ* Aut (diagramFiber G F) := by
  let e := MulEquiv.ofBijective (productAction G F)
    ⟨productAction_injective G F, productAction_surjective G F⟩
  have hc : Continuous e := by
    change Continuous (fun p : G × Aut F => groupAction G F p.1 * baseAction G F p.2)
    exact (continuous_of_discreteTopology (f := groupAction G F) |>.comp continuous_fst).mul
      ((baseAction G F).continuous.comp continuous_snd)
  exact
    { toMulEquiv := e
      continuous_toFun := hc
      continuous_invFun :=
        Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc }

theorem productGroup_apply (g : G) (a : Aut F) :
    productGroup G F (g, a) = productAction G F (g, a) := rfl

end Nyll.ModuliOfCurves.FiniteActions
