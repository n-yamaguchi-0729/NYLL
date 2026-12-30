/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Moving a pair of fillings

A homotopy through pairs with common boundary transports their difference
along the trace of the marked point. Transport along a path in the disk
also identifies differences at two choices of marking.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap FundamentalGroupoid
open scoped Topology Topology.Homotopy unitInterval

universe u

namespace EtaleHomotopy.Difference

open CellLift Cell

variable {n : ℕ} [NeZero n] {Z : TopCat.{u}}
  {g h g' h' : ambient n ⟶ Z} {e : inclusion n ≫ g = inclusion n ≫ h}
  {e' : inclusion n ≫ g' = inclusion n ≫ h'}

/-- Deform the two fillings simultaneously and evaluate at the cubical origin. -/
theorem atOrigin_homotopy (H : g.hom.Homotopy g'.hom) (K : h.hom.Homotopy h'.hom)
    (w : ∀ t a, H (t, inclusion n a) = K (t, inclusion n a)) :
    act (H.evalAt (disk n 0)) (atOrigin g h e) = atOrigin g' h' e' := by
  let G := H.compContinuousMap (disk n).toContinuousMap
  let J := K.compContinuousMap (disk n).toContinuousMap
  have eq (t z) (hz : z ∈ Cube.boundary (Fin n)) : G (t, z) = J (t, z) := by
    obtain ⟨a, ha⟩ := (disk_mem.{u} z).mpr hz
    change H (t, disk n z) = K (t, disk n z)
    rw [← ha, w]
  let f (t : I) (z : Box n) := G (t, z)
  let k (t : I) (z : Box n) := J (t, z)
  let L : (loop (cube g) (cube h) (cube_eq e)).val.Homotopy
      (loop (cube g') (cube h') (cube_eq e')).val := {
    toFun := fun a ↦ pair (f a.1) (k a.1) a.2
    continuous_toFun := continuous_pair (g := f) (h := k) G.continuous J.continuous eq
    map_zero_left := fun z ↦ by
      change pair _ _ z = pair _ _ z
      unfold pair
      split
      · exact G.apply_zero _
      · exact J.apply_zero _
    map_one_left := fun z ↦ by
      change pair _ _ z = pair _ _ z
      unfold pair
      split
      · exact G.apply_one _
      · exact J.apply_one _ }
  have hl (t z) (hz : z ∈ Cube.boundary (Fin n)) : L (t, z) = H.evalAt (disk n 0) t :=
    (loop (G.curry t) (J.curry t) (eq t)).property z hz
  exact congrArg Additive.ofMul (Higher.Collar.transport_homotopy _ L hl)

/-- Simultaneous homotopy of a pair carries its difference along the
path traced by any marked boundary point. -/
theorem act_diff_homotopy (a : shell n) {z z' : Z}
    {hg : g (inclusion n a) = z} {hh : h (inclusion n a) = z}
    {hg' : g' (inclusion n a) = z'} {hh' : h' (inclusion n a) = z'}
    (H : g.hom.Homotopy g'.hom) (K : h.hom.Homotopy h'.hom)
    (w : ∀ t b, H (t, inclusion n b) = K (t, inclusion n b))
    (r : Path z z') (hr : ∀ t, r t = H (t, inclusion n a)) :
    act r (diff a g h e z hg hh) = diff a g' h' e' z' hg' hh' := by
  subst z z'
  have he : r = H.evalAt (inclusion n a) := Path.ext (funext hr)
  subst r
  let p := radial (inclusion n a)
  change act (H.evalAt _) (act (p.map g.hom.continuous) _) =
    act (p.map g'.hom.continuous) _
  rw [← act_trans, act_homotopic (Path.Homotopic.map_trans_evalAt H p), act_trans,
    atOrigin_homotopy (e' := e') H K w]

/-- Transport to another marked point can be computed along any path
between the markings in the disk. -/
theorem act_diff_change_vertex (a b : shell n) {z z' : Z}
    {hg : g (inclusion n a) = z} {hh : h (inclusion n a) = z}
    {hg' : g (inclusion n b) = z'} {hh' : h (inclusion n b) = z'}
    (p : Path (inclusion n a) (inclusion n b))
    (r : Path z z') (hr : ∀ t, r t = g (p t)) :
    act r (diff a g h e z hg hh) = diff b g h e z' hg' hh' := by
  subst z z'
  have he : r = p.map g.hom.continuous := Path.ext (funext hr)
  subst r
  let u := radial (inclusion n a)
  let v := radial (inclusion n b)
  change act (p.map g.hom.continuous) (act (u.map g.hom.continuous) _) =
    act (v.map g.hom.continuous) _
  rw [← act_trans, ← Path.map_trans]
  exact act_homotopic ((path_homotopic (u.trans p) v).map g.hom) _

end EtaleHomotopy.Difference
