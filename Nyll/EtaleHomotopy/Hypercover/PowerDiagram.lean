/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.FinitePower

/-!
# Finite products of base changes of a hypercover

A family of matching data over the common base amounts to compatible
matching data in each factor. At a geometric point the prescribed simplices
can therefore be lifted independently.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Power

variable {X Y Z : Scheme.{u}} {J : Type} [Finite J] (f : J → (X ⟶ Y))
  (U : Hypercover Y)

/-- The termwise product of base changes of an augmented diagram. -/
def diagram : EtaleDiagram X allDegrees where
  obj n hn := obj f (U.π n hn)
  π n hn := π f (U.π n hn)
  etale _ _ := inferInstance
  map {m n} a hm hn := lift f (U.π m hm) (π f (U.π n hn))
    (fun j => proj f (U.π n hn) j ≫ U.map a hm hn)
    (fun j => by rw [Category.assoc, EtaleDiagram.map_π, proj_p])
  map_π _ _ _ := lift_π _ _ _ _ _
  map_id _ _ := by
    apply hom_ext
    · rw [lift_π, Category.id_comp]
    intro j
    rw [lift_proj, EtaleDiagram.map_id, Category.comp_id, Category.id_comp]
  map_comp a b hl hm hn := by
    apply hom_ext
    · rw [lift_π, Category.assoc, lift_π, lift_π]
    intro j
    rw [lift_proj, Category.assoc, lift_proj, lift_proj_assoc, Category.assoc,
      U.map_comp a b hl hm hn]

/-- Projection to a factor, over its base map. -/
def projection (j : J) : (diagram f U).Hom U.toEtaleDiagram (f j) where
  app n hn := proj f (U.π n hn) j
  w n hn := proj_p _ _ _
  naturality {m n} a hm hn := lift_proj f (U.π m hm) (π f (U.π n hn))
    (fun k => proj f (U.π n hn) k ≫ U.map a hm hn)
    (fun k => by rw [Category.assoc, EtaleDiagram.map_π, proj_p]) j

/-- Degreewise joint detection by the structure map and the product projections. -/
theorem diagram_ext {S : Scheme.{u}} {n : ℕ} {a b : S ⟶ (diagram f U).obj n trivial}
    (h : a ≫ (diagram f U).π n trivial = b ≫ (diagram f U).π n trivial)
    (hj : ∀ j, a ≫ (projection f U j).app n trivial = b ≫ (projection f U j).app n trivial) :
    a = b := hom_ext f (U.π n trivial) h hj

variable {V : EtaleDiagram Z allDegrees} (g : Z ⟶ X)
  (v : ∀ j, V.Hom U.toEtaleDiagram (g ≫ f j))

/-- The component of the universal morphism in one degree. -/
def liftApp (n : ℕ) : V.obj n trivial ⟶ (diagram f U).obj n trivial :=
  lift f (U.π n trivial) (V.π n trivial ≫ g) (fun j => (v j).app n trivial)
    (fun j => ((v j).w n trivial).trans (Category.assoc _ _ _).symm)

@[reassoc (attr := simp)]
theorem liftApp_π (n : ℕ) :
    liftApp f U g v n ≫ (diagram f U).π n trivial = V.π n trivial ≫ g :=
  lift_π f (U.π n trivial) _ _ (fun j => ((v j).w n trivial).trans (Category.assoc _ _ _).symm)

@[reassoc (attr := simp)]
theorem liftApp_proj (j : J) (n : ℕ) :
    liftApp f U g v n ≫ (projection f U j).app n trivial = (v j).app n trivial :=
  lift_proj f (U.π n trivial) _ (fun k => (v k).app n trivial)
    (fun k => ((v k).w n trivial).trans (Category.assoc _ _ _).symm) j

/-- The universal map to a product of base changes. -/
def diagramLift : V.Hom (diagram f U) g where
  app n _ := liftApp f U g v n
  w n _ := liftApp_π _ _ _ _ n
  naturality a hm hn := by
    apply diagram_ext f U
    · rw [Category.assoc, Category.assoc, EtaleDiagram.map_π, liftApp_π, liftApp_π,
        EtaleDiagram.map_π_assoc]
    intro j
    rw [Category.assoc, Category.assoc, (projection f U j).naturality,
      liftApp_proj, liftApp_proj_assoc, (v j).naturality]

@[reassoc (attr := simp)]
theorem diagramLift_proj (j : J) (n : ℕ) :
    (diagramLift f U g v).app n trivial ≫ (projection f U j).app n trivial =
      (v j).app n trivial := liftApp_proj _ _ _ _ _ _

/-- Matching maps of a finite product of base changes are surjective. -/
theorem surjective_comparison (n : ℕ) :
    Surjective ((diagram f U).comparison n trivial) := by
  apply surjective_of_geometric_lift
  intro P i b
  have := U.surjective n
  choose y hy using fun j => exists_geometric_lift (U.comparison n trivial)
    (b ≫ ((projection f U j).prior n trivial).matchingMap)
  let p := b ≫ ((diagram f U).prior n trivial).matchingπ
  have hp (j : J) : y j ≫ U.π n trivial = p ≫ f j := by
    rw [← U.comparison_π, ← Category.assoc, hy, Category.assoc,
      EtaleDiagram.Hom.matchingMap_π, ← Category.assoc]
  let t : P.spec i ⟶ (diagram f U).obj n trivial := lift f (U.π n trivial) p y hp
  have hπ : t ≫ (diagram f U).π n trivial = p := lift_π _ _ _ _ _
  have hj (j : J) : t ≫ (projection f U j).app n trivial = y j :=
    lift_proj f (U.π n trivial) p y hp j
  refine ⟨t, EtaleDiagram.matching_ext ?_ ?_⟩
  · rw [Category.assoc, EtaleDiagram.comparison_π, hπ]
  intro m a hm
  rw [Category.assoc, EtaleDiagram.comparison_face]
  apply diagram_ext f U
  · have left : (t ≫ (diagram f U).map a trivial trivial) ≫ (diagram f U).π m trivial = p := by
      rw [Category.assoc, EtaleDiagram.map_π, hπ]
    exact left.trans ((Category.assoc b _ _).trans (congrArg (b ≫ ·)
      (((diagram f U).prior n trivial).face_π a hm))).symm
  intro j
  have e := congrArg (· ≫ (U.prior n trivial).face a hm) (hy j)
  rw [Category.assoc, EtaleDiagram.comparison_face, Category.assoc,
    EtaleDiagram.Hom.matchingMap_face, ← Category.assoc] at e
  have left : (t ≫ (diagram f U).map a trivial trivial) ≫ (projection f U j).app m trivial =
      y j ≫ U.map a trivial trivial := by
    rw [Category.assoc, (projection f U j).naturality, ← Category.assoc, hj]
  exact left.trans e

/-- The finite product over `X` of the pullbacks of `U` along a family `f`. -/
def hypercover : Hypercover X where
  toEtaleDiagram := diagram f U
  surjective := surjective_comparison f U

end Power

end EtaleHomotopy
