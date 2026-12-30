/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Sharp
public import Nyll.EtaleHomotopy.Whitehead.GroupFactors

/-!
# Condition (b) of the pro-Whitehead theorem

At a specified stage of a connected pro-map, refine so that the kernel
condition holds at one degree or the image condition holds at another.
The choices of refinement may depend on the degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy

namespace ProHoPointedSSet

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}}

/-- Isomorphism on the positive homotopy pro-groups of connected objects. -/
def HomotopyGroupEquivalence (f : P ⟶ Q) : Prop :=
  ∀ (n : ℕ) [NeZero n], IsIso ((homotopyProπ n).map ((Pro.map connectedInclusion).map f))

theorem homotopyGroupEquivalence_of_weakEquivalence (f : P ⟶ Q)
    (h : proWeakEquivalences ((Pro.map connectedInclusion).map f)) :
    HomotopyGroupEquivalence f :=
  fun n _ ↦ isIso_π_of_weakEquivalence n _ h

end ProHoPointedSSet

namespace Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (h : ProHoPointedSSet.HomotopyGroupEquivalence f)

include h

theorem exists_kernel (n : ℕ) :
    ∃ (s : Stage f) (d : Refinement s r), ∀ [NeZero n],
      (Higher.map (Fin n) s.inclusion.hom (x := Higher.point s.X) rfl).ker ≤
        (Higher.map (Fin n) d.source.hom (x := Higher.point s.X) rfl).ker := by
  cases n with
  | zero =>
    obtain ⟨d, _⟩ := (r.restrictSquare (𝟙 _)).realize
    refine ⟨_, d, ?_⟩
    intro hz
    exact False.elim (hz.out rfl)
  | succ n =>
    obtain ⟨s, d, m, e, _⟩ := r.exists_model_diagonal (homotopyπIso (n + 1)) (h (n + 1))
    refine ⟨s, d, ?_⟩
    intro _
    exact d.kills_kernel m e

theorem exists_image (n : ℕ) [NeZero n] :
    ∃ (s : Stage f) (d : Refinement s r),
      ∀ {x : SSet.toTop.obj s.X.right}, x = Higher.point s.X →
        ∀ p : HomotopyGroup (Fin n) (SSet.toTop.obj s.B.right) (s.inclusion x),
          ∃ q : HomotopyGroup (Fin n) (SSet.toTop.obj r.X.right) (d.source x),
            Higher.map _ d.target.hom (ConcreteCategory.congr_hom d.realize x) p =
              Higher.map _ r.inclusion.hom rfl q := by
  obtain ⟨s, d, m, _, e⟩ := r.exists_model_diagonal (homotopyπIso n) (h n)
  exact ⟨s, d, fun hx ↦ d.lifts_image m e hx⟩

end Whitehead.Stage

end EtaleHomotopy
