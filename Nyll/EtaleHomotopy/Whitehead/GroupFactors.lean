/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.RealizedSquare

/-!
# The two group conditions for relative lifting

A diagonal in groups kills the kernel of the inclusion at the finer
stage. It also factors the image of the target transition through
the inclusion at the coarser stage. We give the formulas at the actual
images of the marked point used as basepoints by the disk calculation.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead

variable {n : ℕ} [NeZero n] {A B C D : TopCat.{u}}

private theorem kernel_at_image (i : A ⟶ B) (a : A ⟶ C) {x : A} {y : B} {z : C}
    (hi : i x = y) (ha : a x = z)
    (m : HomotopyGroup (Fin n) B y →* HomotopyGroup (Fin n) C z)
    (e : ∀ p, m (Higher.map (Fin n) i.hom hi p) = Higher.map (Fin n) a.hom ha p) :
    (Higher.map (Fin n) i.hom (x := x) rfl).ker ≤
      (Higher.map (Fin n) a.hom (x := x) rfl).ker := by
  subst y z
  intro p hp
  change Higher.map (Fin n) i.hom (x := x) rfl p = 1 at hp
  change Higher.map (Fin n) a.hom (x := x) rfl p = 1
  rw [← e, hp, map_one]

private theorem image_at_image (i : A ⟶ B) (j : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)
    (s : i ≫ b = a ≫ j) {x : A} {y : B} {z : C} {w : D}
    (hi : i x = y) (ha : a x = z) (hj : j z = w) (hb : b y = w)
    (m : HomotopyGroup (Fin n) B y →* HomotopyGroup (Fin n) C z)
    (e : ∀ p, Higher.map (Fin n) j.hom hj (m p) = Higher.map (Fin n) b.hom hb p)
    (p : HomotopyGroup (Fin n) B (i x)) :
    ∃ q : HomotopyGroup (Fin n) C (a x),
      Higher.map _ b.hom (ConcreteCategory.congr_hom s x) p = Higher.map _ j.hom rfl q := by
  cases hi
  cases ha
  cases hj
  exact ⟨m p, (e p).symm⟩

namespace Stage.Refinement

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {s r : Stage f} (d : Refinement s r)
  (m : (realizedπ n).obj s.B ⟶ (realizedπ n).obj r.X)

/-- The kernel at the finer stage vanishes on passage to the coarser stage. -/
theorem kills_kernel (hl : (realizedπ n).map s.inc ≫ m = (realizedπ n).map d.src) :
    (Higher.map (Fin n) s.inclusion.hom (x := Higher.point s.X) rfl).ker ≤
      (Higher.map (Fin n) d.source.hom (x := Higher.point s.X) rfl).ker :=
  kernel_at_image s.inclusion d.source (Higher.map_point s.inc) (Higher.map_point d.src)
    m.hom (ConcreteCategory.congr_hom hl)

/-- The image of the target transition lifts at the coarser stage. -/
theorem lifts_image (hr : m ≫ (realizedπ n).map r.inc = (realizedπ n).map d.tgt)
    {x : SSet.toTop.obj s.X.right} (hx : x = Higher.point s.X)
    (p : HomotopyGroup (Fin n) (SSet.toTop.obj s.B.right) (s.inclusion x)) :
    ∃ q : HomotopyGroup (Fin n) (SSet.toTop.obj r.X.right) (d.source x),
      Higher.map _ d.target.hom (ConcreteCategory.congr_hom d.realize x) p =
        Higher.map _ r.inclusion.hom rfl q := by
  subst x
  exact image_at_image s.inclusion r.inclusion d.source d.target d.realize
    (Higher.map_point s.inc) (Higher.map_point d.src) (Higher.map_point r.inc)
    (Higher.map_point d.tgt) m.hom (ConcreteCategory.congr_hom hr) p

end Stage.Refinement

end EtaleHomotopy.Whitehead
