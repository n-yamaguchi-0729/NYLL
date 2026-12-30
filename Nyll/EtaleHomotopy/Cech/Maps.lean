/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cech

/-!
# Maps into Čech nerves

A map to a Čech nerve over a specified map of bases is equivalent to a map
on vertices. This gives functoriality in commutative squares of étale maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram.Cech

variable {X Y A B : Scheme.{u}} {U : EtaleDiagram X allDegrees}
  {f : X ⟶ Y} (p : B ⟶ Y) [Etale p]
  (v : U.obj 0 trivial ⟶ B) (h : v ≫ p = U.π 0 trivial ≫ f)

/-- The map to the Čech nerve specified at its vertices. -/
def ofVertices : U.Hom (cech p) f where
  app n _ := lift p (U.π n trivial ≫ f)
    (fun i => U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) trivial trivial ≫ v)
    (fun _ => by rw [Category.assoc, h, map_π_assoc])
  w _ _ := lift_π _ _ _ _
  naturality {m n} a hm hn := by
    apply hom_ext p
    intro i
    rw [Category.assoc, Category.assoc, map_proj, lift_proj, lift_proj,
      ← Category.assoc, ← U.map_comp _ _ trivial trivial trivial, SimplexCategory.const_comp]

@[reassoc (attr := simp)]
theorem ofVertices_proj (n : ℕ) (i : Fin (n + 1)) :
    (ofVertices p v h).app n trivial ≫ proj p i =
      U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) trivial trivial ≫ v := lift_proj _ _ _ _ _

theorem ofVertices_zero : (ofVertices p v h).app 0 trivial ≫ proj p (n := 0) 0 = v := by
  rw [ofVertices_proj, SimplexCategory.const_eq_id, U.map_id, Category.id_comp]

/-- Any map into a Čech nerve acts vertex by vertex. -/
theorem app_proj (φ : U.Hom (cech p) f) (n : ℕ) (i : Fin (n + 1)) :
    φ.app n trivial ≫ proj p i = U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) trivial trivial ≫
      φ.app 0 trivial ≫ proj p (n := 0) 0 := by
  rw [φ.naturality_assoc, map_proj]
  rfl

/-- The vertex map determines the map to the Čech nerve. -/
theorem hom_ext_vertices {φ ψ : U.Hom (cech p) f}
    (e : φ.app 0 trivial ≫ proj p (n := 0) 0 = ψ.app 0 trivial ≫ proj p (n := 0) 0) :
    φ = ψ := by
  apply Hom.ext
  funext n hn
  apply hom_ext p
  intro i
  rw [app_proj p φ, app_proj p ψ, e]

/-- The universal property of the Čech nerve. -/
def homEquiv (U : EtaleDiagram X allDegrees) (f : X ⟶ Y) :
    U.Hom (cech p) f ≃ {v : U.obj 0 trivial ⟶ B // v ≫ p = U.π 0 trivial ≫ f} where
  toFun φ := ⟨φ.app 0 trivial ≫ proj p (n := 0) 0, by rw [Category.assoc, proj_p, φ.w]⟩
  invFun v := ofVertices p v.val v.property
  left_inv φ := hom_ext_vertices p (ofVertices_zero _ _ _)
  right_inv _ := Subtype.ext (ofVertices_zero _ _ _)

/-- The map of Čech nerves associated to a square of étale maps. -/
def map (q : A ⟶ X) [Etale q] (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ p = q ≫ f) :
    (cech q).Hom (cech p) f :=
  ofVertices p (proj q (n := 0) 0 ≫ g) (by rw [Category.assoc, w, proj_p_assoc])

@[reassoc (attr := simp)]
theorem map_app_proj (q : A ⟶ X) [Etale q] (g : A ⟶ B) (f : X ⟶ Y)
    (w : g ≫ p = q ≫ f) (n : ℕ) (i : Fin (n + 1)) :
    (map p q g f w).app n trivial ≫ proj p i = proj q i ≫ g := by
  rw [map, ofVertices_proj, map_proj_assoc]
  rfl

/-- The identity square acts as the identity on Čech simplices. -/
theorem map_id (g : B ⟶ B) (f : Y ⟶ Y) (w : g ≫ p = p ≫ f)
    (e : g = 𝟙 _) (n : ℕ) : (map p p g f w).app n trivial = 𝟙 _ := by
  apply hom_ext p
  intro i
  rw [map_app_proj, e, Category.comp_id, Category.id_comp]

variable {Z C : Scheme.{u}}

/-- The action of a composite square. -/
theorem map_comp (q : A ⟶ X) [Etale q] (r : C ⟶ Z) [Etale r]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ p = q ≫ f)
    (k : C ⟶ A) (l : Z ⟶ X) (d : k ≫ q = r ≫ l)
    (b : C ⟶ B) (a : Z ⟶ Y) (t : b ≫ p = r ≫ a) (e : b = k ≫ g) (n : ℕ) :
    (map p r b a t).app n trivial =
      (map q r k l d).app n trivial ≫ (map p q g f w).app n trivial := by
  apply hom_ext p
  intro i
  rw [map_app_proj, e, Category.assoc, map_app_proj, map_app_proj_assoc]

/-- Naturality of the universal map in the source and target. -/
theorem ofVertices_naturality (q : A ⟶ X) [Etale q]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ p = q ≫ f)
    {T S : Scheme.{u}} {V : EtaleDiagram T allDegrees} {W : EtaleDiagram S allDegrees}
    {l : T ⟶ S} (φ : V.Hom W l) {t : T ⟶ X} {a : S ⟶ Y}
    (u : V.obj 0 trivial ⟶ A) (hu : u ≫ q = V.π 0 trivial ≫ t)
    (b : W.obj 0 trivial ⟶ B) (hb : b ≫ p = W.π 0 trivial ≫ a)
    (e : φ.app 0 trivial ≫ b = u ≫ g) (n : ℕ) :
    φ.app n trivial ≫ (ofVertices p b hb).app n trivial =
      (ofVertices q u hu).app n trivial ≫ (map p q g f w).app n trivial := by
  apply hom_ext p
  intro i
  rw [Category.assoc, Category.assoc, ofVertices_proj, map_app_proj, ofVertices_proj_assoc,
    ← e, φ.naturality_assoc]

end EtaleDiagram.Cech

end EtaleHomotopy
