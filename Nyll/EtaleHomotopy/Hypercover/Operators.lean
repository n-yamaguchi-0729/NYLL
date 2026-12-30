/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Rigid

/-!
# Operators into a new degree of a rigid diagram

A proposed extension specifies the cover of the matching scheme and lifts
of the surjections `[n] → [m]`. The uniqueness of pointed lifts forces
compatibility with composition of surjections. Epi–mono factorization then
gives all operators involving the new degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X : Scheme.{u}} {n : ℕ} (U : EtaleDiagram X (belowDegree n))

/-- The boundary of a possibly degenerate simplex specified by a lower degree. -/
def inducedBoundary {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    U.Boundary (U.π m hm) where
  app b hl := U.map (b ≫ a) hl hm
  w b hl := U.map_π (b ≫ a) hl hm
  naturality b c hk hl := by
    rw [Category.assoc, U.map_comp b (c ≫ a) hk hl hm]

/-- Classifying map to the matching object, attached to a lower simplex and an operator. -/
def induced {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) : U.obj m hm ⟶ U.matching :=
  (U.inducedBoundary a hm).lift

@[reassoc (attr := simp)]
theorem induced_π {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    U.induced a hm ≫ U.matchingπ = U.π m hm :=
  (U.inducedBoundary a hm).lift_π

@[reassoc (attr := simp)]
theorem induced_face {l m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (b : ⦋l⦌ ⟶ ⦋n⦌)
    (hm : m < n) (hl : l < n) :
    U.induced a hm ≫ U.face b hl = U.map (b ≫ a) hl hm :=
  (U.inducedBoundary a hm).lift_face b hl

@[reassoc]
theorem map_induced {l m : ℕ} (a : ⦋n⦌ ⟶ ⦋l⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) (hl : l < n) (hm : m < n) :
    U.map b hl hm ≫ U.induced a hl = U.induced (a ≫ b) hm := by
  refine matching_ext ?_ fun {k} c hk => ?_
  · rw [Category.assoc, induced_π, induced_π, map_π]
  · rw [Category.assoc, induced_face, induced_face, ← Category.assoc,
      U.map_comp (c ≫ a) b hk hl hm]

end EtaleDiagram

namespace RigidDiagram

variable {P : PointFamily.{u}} {X : Scheme.{u}} {n : ℕ}
  (U : RigidDiagram P X (belowDegree n))

/-- The data needed to extend a pointed rigid diagram by one degree. -/
structure Layer where
  /-- The new scheme. -/
  obj : Scheme.{u}
  /-- Its comparison to the previous matching scheme. -/
  p : obj ⟶ U.matching
  /-- The rigid covering in the new degree. -/
  cover : RigidCover P p
  /-- Chosen degeneracies. -/
  degeneracy {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) : U.obj m hm ⟶ obj
  /-- The boundary of a degeneracy. -/
  degeneracy_p : ∀ {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n),
    degeneracy a hm ≫ p = U.induced a hm
  /-- Degeneracies are pointed. -/
  preserves : ∀ {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n),
    (U.cover m hm).Preserves cover (degeneracy a hm)

namespace Layer

variable {U} (L : U.Layer)

attribute [reassoc (attr := simp)] degeneracy_p

/-- Degeneracies compose by uniqueness of pointed lifts of boundaries. -/
@[reassoc]
theorem map_degeneracy (h : U.Pointed) {l m : ℕ}
    (a : ⦋n⦌ ⟶ ⦋l⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) [Epi a] [Epi b] (hl : l < n) (hm : m < n) :
    U.map b hl hm ≫ L.degeneracy a hl = L.degeneracy (a ≫ b) hm := by
  refine RigidCover.Preserves.unique
    (RigidCover.Preserves.comp (h b hl hm) (L.preserves a hl)) (L.preserves (a ≫ b) hm) ?_
  rw [Category.assoc, degeneracy_p, degeneracy_p, U.map_induced]

/-- Restriction from the new degree. -/
def down {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) : L.obj ⟶ U.obj m hm :=
  L.p ≫ U.face a hm

/-- For a simplex operator with smaller target, its image is also smaller. -/
theorem image_lt {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (hm : m < n) :
    (image a).len < n :=
  lt_of_le_of_lt (SimplexCategory.len_le_of_mono (image.ι a)) hm

/-- Restriction into the new degree via the image factorization. -/
def up {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) : U.obj m hm ⟶ L.obj :=
  U.map (image.ι a) (image_lt a hm) hm ≫ L.degeneracy (factorThruImage a) (image_lt a hm)

@[reassoc]
theorem up_factor {l m : ℕ} {a : ⦋n⦌ ⟶ ⦋m⦌} (e : ⦋n⦌ ⟶ ⦋l⦌) (i : ⦋l⦌ ⟶ ⦋m⦌)
    [Epi e] [Mono i] (fac : e ≫ i = a) (hl : l < n) (hm : m < n) :
    L.up a hm = U.map i hl hm ≫ L.degeneracy e hl := by
  have eq : (image a).len = l := congrArg SimplexCategory.len (SimplexCategory.image_eq fac)
  subst l
  have h₁ : image.ι a = i := SimplexCategory.image_ι_eq fac
  have h₂ : factorThruImage a = e := SimplexCategory.factorThruImage_eq fac
  subst i
  subst e
  rfl

theorem up_epi {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :
    L.up a hm = L.degeneracy a hm := by
  rw [L.up_factor a (𝟙 _) (Category.comp_id a) hm hm, U.map_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem up_p {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    L.up a hm ≫ L.p = U.induced a hm := by
  unfold up
  rw [Category.assoc, degeneracy_p, U.map_induced, image.fac]

@[reassoc (attr := simp)]
theorem up_down {l m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (b : ⦋l⦌ ⟶ ⦋n⦌) (hm : m < n) (hl : l < n) :
    L.up a hm ≫ L.down b hl = U.map (b ≫ a) hl hm := by
  rw [down, up_p_assoc, U.induced_face]

@[reassoc]
theorem down_map {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (hl : l < n) (hm : m < n) :
    L.down b hm ≫ U.map a hl hm = L.down (a ≫ b) hl := by
  rw [down, down, Category.assoc, U.face_map]

@[reassoc]
theorem map_up_of_epi (h : U.Pointed) {l m : ℕ}
    (a : ⦋n⦌ ⟶ ⦋l⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) [Epi a] (hl : l < n) (hm : m < n) :
    U.map b hl hm ≫ L.up a hl = L.up (a ≫ b) hm := by
  have fac : (a ≫ factorThruImage b) ≫ image.ι b = a ≫ b := by
    rw [Category.assoc, image.fac]
  have e := U.map_comp (factorThruImage b) (image.ι b) hl (image_lt b hm) hm
  rw [image.fac] at e
  rw [L.up_factor _ _ fac (image_lt b hm) hm, e, Category.assoc, L.up_epi,
    L.map_degeneracy h]

@[reassoc]
theorem map_up (h : U.Pointed) {l m : ℕ}
    (a : ⦋n⦌ ⟶ ⦋l⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) (hl : l < n) (hm : m < n) :
    U.map b hl hm ≫ L.up a hl = L.up (a ≫ b) hm := by
  rw [L.up_factor _ _ (image.fac a) (image_lt a hl) hl, ← L.up_epi, ← Category.assoc,
    ← U.map_comp, L.map_up_of_epi h, ← Category.assoc, image.fac]

/-- Every nonidentity endomorphism of the top simplex factors through a smaller one. -/
theorem end_factor (a : ⦋n⦌ ⟶ ⦋n⦌) (ha : a ≠ 𝟙 _) :
    (image a).len < n := by
  have h : (image a).len ≤ n := SimplexCategory.len_le_of_mono (image.ι a)
  refine lt_of_le_of_ne h fun eq => ha ?_
  have hi : IsIso (image.ι a) := (SimplexCategory.isIso_iff_of_mono _).mpr eq
  have : Epi a := by
    rw [← image.fac a]
    infer_instance
  exact SimplexCategory.eq_id_of_epi a

/-- Action of an endomorphism of the top simplex. -/
def endMap (a : ⦋n⦌ ⟶ ⦋n⦌) : L.obj ⟶ L.obj := by
  classical
  exact if ha : a = 𝟙 _ then 𝟙 _
    else L.down (image.ι a) (end_factor a ha) ≫ L.up (factorThruImage a) (end_factor a ha)

@[simp]
theorem endMap_id : L.endMap (𝟙 ⦋n⦌) = 𝟙 _ := dite_eq_left rfl

/-- The endomorphism acts through any epi–mono presentation. -/
theorem endMap_factor {l : ℕ} {a : ⦋n⦌ ⟶ ⦋n⦌}
    (e : ⦋n⦌ ⟶ ⦋l⦌) (i : ⦋l⦌ ⟶ ⦋n⦌) [Epi e] [Mono i] (fac : e ≫ i = a) (hl : l < n) :
    L.endMap a = L.down i hl ≫ L.up e hl := by
  have hn : a ≠ 𝟙 _ := by
    intro h
    have : Mono e := mono_of_mono_fac (fac.trans h)
    exact Nat.not_le_of_gt hl (SimplexCategory.le_of_mono e)
  have eq : (image a).len = l := congrArg SimplexCategory.len (SimplexCategory.image_eq fac)
  subst l
  have h₁ : image.ι a = i := SimplexCategory.image_ι_eq fac
  have h₂ : factorThruImage a = e := SimplexCategory.factorThruImage_eq fac
  subst i
  subst e
  exact dite_eq_right hn

@[reassoc]
theorem down_up_of_mono {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌)
    [Mono b] (hm : m < n) : L.down b hm ≫ L.up a hm = L.endMap (a ≫ b) := by
  have fac : factorThruImage a ≫ image.ι a ≫ b = a ≫ b := by
    rw [← Category.assoc, image.fac]
  rw [L.endMap_factor _ _ fac (image_lt a hm),
    L.up_factor _ _ (image.fac a) (image_lt a hm) hm, ← L.up_epi, L.down_map_assoc]

@[reassoc]
theorem down_up (h : U.Pointed) {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌)
    (hm : m < n) : L.down b hm ≫ L.up a hm = L.endMap (a ≫ b) := by
  have hi := lt_of_le_of_lt (SimplexCategory.len_le_of_epi (factorThruImage b)) hm
  have e := L.down_map (factorThruImage b) (image.ι b) hm hi
  rw [image.fac] at e
  rw [← e, Category.assoc, L.map_up h, L.down_up_of_mono, Category.assoc, image.fac]

@[reassoc]
theorem endMap_down {l : ℕ} (a : ⦋l⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋n⦌) (hl : l < n) :
    L.endMap b ≫ L.down a hl = L.down (a ≫ b) hl := by
  by_cases e : b = 𝟙 _
  · rw [e, endMap_id, Category.id_comp, Category.comp_id]
  rw [L.endMap_factor _ _ (image.fac b) (end_factor b e), Category.assoc, L.up_down,
    L.down_map, Category.assoc, image.fac]

@[reassoc]
theorem up_endMap (h : U.Pointed) {m : ℕ} (a : ⦋n⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    L.up b hm ≫ L.endMap a = L.up (a ≫ b) hm := by
  by_cases e : a = 𝟙 _
  · rw [e, endMap_id, Category.comp_id, Category.id_comp]
  rw [L.endMap_factor _ _ (image.fac a) (end_factor a e), L.up_down_assoc, L.map_up h,
    ← Category.assoc, image.fac]

@[reassoc]
theorem endMap_comp (h : U.Pointed) (a b : ⦋n⦌ ⟶ ⦋n⦌) :
    L.endMap b ≫ L.endMap a = L.endMap (a ≫ b) := by
  by_cases e : a = 𝟙 _
  · rw [e, endMap_id, Category.comp_id, Category.id_comp]
  rw [L.endMap_factor _ _ (image.fac a) (end_factor a e), L.endMap_down_assoc,
    L.down_up h, ← Category.assoc, image.fac]

end Layer

end RigidDiagram

end EtaleHomotopy
