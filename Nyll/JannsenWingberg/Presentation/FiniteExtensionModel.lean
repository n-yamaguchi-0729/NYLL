/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Profinite.ProPResidual
public import Nyll.JannsenWingberg.Presentation.Relators
public import Nyll.JannsenWingberg.Tame.TameFrobenius

/-!
# The relative presentation with all finite-extension parameters

The degree `n`, residue degree `f`, cyclotomic depth `s`, Frobenius unit `g`,
set-theoretic inverse-character lift `β`, and the two odd-degree choices are kept
in the relator of Definition 1.6 of `padic_AbsoluteGalois_Simplification.tex`.
The wild normal closure is pro-`p`. For positive residue degree `f`, the full
tame quotient is retained, as proved in `FiniteExtensionModelWildKernel`.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ProCGroups ProCGroups.Presentations ProCGroups.Generation

universe u v

variable (p : ℕ) [Fact p.Prime]

section Words

variable {G : Type u} {H : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- The ordered normalized word with arbitrary prescribed inverse-character lifts.
The exponents `k = 1` and `k = 2` give the two words of Definition 1.6. -/
def normalizedWord (b : ℕ → ℤ_[p]) (x ρ : G) (k : ℕ) : G :=
  profinitePower
    (((List.range (p - 1)).map (fun j => padicPower p x (b j) * ρ ^ k)).prod)
    (normExponent p)

/-- Continuous homomorphisms preserve the ordered normalized word. -/
theorem map_normalizedWord (φ : G →ₜ* H) (b : ℕ → ℤ_[p]) (x ρ : G) (k : ℕ) :
    φ (normalizedWord p b x ρ k) = normalizedWord p b (φ x) (φ ρ) k := by
  have hmap : (φ ∘ fun j : ℕ => padicPower p x (b j) * ρ ^ k) =
      fun j : ℕ => padicPower p (φ x) (b j) * φ ρ ^ k := by
    funext j
    simp only [Function.comp_apply, padicPower, map_mul, map_pow, map_profinitePower]
  simp only [normalizedWord, map_profinitePower, map_list_prod, List.map_map, hmap]

/-- At the trivial wild element, the normalized word depends only on the tame power. -/
theorem normalizedWord_one (b : ℕ → ℤ_[p]) (ρ : G) (k : ℕ) :
    normalizedWord p b 1 ρ k = ((profinitePower ρ (normExponent p)) ^ k) ^ (p - 1) := by
  simp only [normalizedWord, padicPower, one_profinitePower, one_mul, List.map_const',
    List.length_range, List.prod_replicate, profinitePower_pow]

/-- The commutator with the manuscript's convention. -/
def commutatorWord (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- The odd-degree auxiliary word, retaining the chosen integer lifts `a` and `b`. -/
def wildAuxiliary (f : ℕ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
    (a b : ℤ) (σ τ x₁ : G) : G :=
  let π₂ := primeIdempotent ⟨2, Nat.prime_two⟩
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let σT := profinitePower (TamePresentation.sigma (p ^ f)) π₂
  let τT := profinitePower (TamePresentation.tau (p ^ f)) π₂
  let ρ := τ₂ ^ (p + 1)
  let u := σ₂ * τ₂ ^ a
  let v := σ₂ * τ₂ ^ b
  let z := τ₂ ^ ((p + 1) / 2)
  let ρT := τT ^ (p + 1)
  let uT := σT * τT ^ a
  let A := normalizedWord p (fun j => (β (ρT ^ j) : ℤ_[p])) x₁ ρ 2
  let B := normalizedWord p (fun j => (β (uT ^ j) : ℤ_[p])) A u 2
  (ρ * x₁ * ρ⁻¹) * (u * A * u⁻¹) * (v * B * v⁻¹) * (z * B * z⁻¹)

/-- Continuous homomorphisms preserve the complete odd-degree auxiliary word. -/
theorem map_wildAuxiliary (φ : G →ₜ* H) (f : ℕ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
    (a b : ℤ) (σ τ x₁ : G) :
    φ (wildAuxiliary p f β a b σ τ x₁) =
      wildAuxiliary p f β a b (φ σ) (φ τ) (φ x₁) := by
  simp only [wildAuxiliary, map_mul, map_inv, map_pow, map_zpow,
    map_profinitePower, map_normalizedWord]

/-- The ordered commutator product in even and odd degree. -/
def commutatorProduct (n : ℕ) (x : ℕ → G) (y : G) : G :=
  if n % 2 = 0 then
    ((List.range (n / 2)).map (fun j => commutatorWord (x (2 * j + 1)) (x (2 * j + 2)))).prod
  else
    commutatorWord (x 1) y *
      ((List.range ((n - 1) / 2)).map
        (fun j => commutatorWord (x (2 * j + 2)) (x (2 * j + 3)))).prod

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
/-- Continuous homomorphisms preserve both parity cases of the commutator product. -/
theorem map_commutatorProduct (φ : G →ₜ* H) (n : ℕ) (x : ℕ → G) (y : G) :
    φ (commutatorProduct n x y) = commutatorProduct n (fun i => φ (x i)) (φ y) := by
  unfold commutatorProduct
  split_ifs <;>
    simp only [commutatorWord, map_mul, map_inv, map_list_prod, List.map_map,
      Function.comp_def]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Trivial wild generators make the commutator product trivial in both parity cases. -/
theorem commutatorProduct_one (n : ℕ) (y : G) :
    commutatorProduct n (fun _ => 1) y = 1 := by
  unfold commutatorProduct
  split_ifs <;>
    simp only [commutatorWord, inv_one, one_mul, mul_one, mul_inv_cancel,
      List.map_const', List.prod_replicate, one_pow]

/-- The exact wild relator for arbitrary extension degree and cyclotomic depth. -/
def wildRelator (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (σ τ : G) (x : ℕ → G) : G :=
  (σ * x 0 * σ⁻¹)⁻¹ *
    (padicPower p
      (normalizedWord p (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) (x 0) τ 1)
      (g : ℤ_[p]) * x 1 ^ (p ^ s) *
      commutatorProduct n x (wildAuxiliary p f β a b σ τ (x 1)))

/-- The complete wild relator is natural under continuous homomorphisms. -/
theorem map_wildRelator (φ : G →ₜ* H) (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (σ τ : G) (x : ℕ → G) :
    φ (wildRelator p f n s g β a b σ τ x) =
      wildRelator p f n s g β a b (φ σ) (φ τ) (fun i => φ (x i)) := by
  simp only [wildRelator, padicPower, map_mul, map_inv, map_pow, map_profinitePower,
    map_normalizedWord, map_commutatorProduct, map_wildAuxiliary]

end Words

/-- The two tame symbols and the `n + 1` wild symbols. -/
abbrev Generator (n : ℕ) := TamePresentation.Generator ⊕ Fin (n + 1)

/-- The free profinite group on the full finite-extension generating family. -/
abbrev Free (n : ℕ) : Type := FreeProfinite.Carrier (Generator n)

/-- Extend the finite family by the identity so the ordered relator uses natural indices. -/
def wildSequence {G : Type*} [One G] (n : ℕ) (v : Generator n → G) (i : ℕ) : G :=
  if hi : i < n + 1 then v (Sum.inr ⟨i, hi⟩) else 1

/-- The extension of the finite family agrees with every original wild generator. -/
theorem wildSequence_of_lt {G : Type*} [One G] (n : ℕ) (v : Generator n → G)
    (i : ℕ) (hi : i < n + 1) : wildSequence n v i = v (Sum.inr ⟨i, hi⟩) := by
  rw [wildSequence, dite_eq_left hi]

/-- Homomorphisms preserve the extension of the finite wild family. -/
theorem map_wildSequence {G H : Type*} [MulOneClass G] [MulOneClass H]
    (φ : G →* H) (n : ℕ) (v : Generator n → G) (i : ℕ) :
    φ (wildSequence n v i) = wildSequence n (fun j => φ (v j)) i := by
  unfold wildSequence
  split_ifs
  · rfl
  · exact map_one φ

/-- The finite wild family in the original free profinite group. -/
def wild (n : ℕ) : Set (Free n) :=
  Set.range (fun i : Fin (n + 1) => FreeProfinite.of (Sum.inr i))

/-- The tame relator with residue cardinality `p ^ f`. -/
def freeTameRelator (f n : ℕ) : Free n :=
  TamePresentation.relator (p ^ f)
    (FreeProfinite.of (Sum.inl .frobenius)) (FreeProfinite.of (Sum.inl .inertia))

/-- The exact wild relator evaluated at the original free generating family. -/
def freeWildRelator (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) : Free n :=
  wildRelator p f n s g β a b
    (FreeProfinite.of (Sum.inl .frobenius)) (FreeProfinite.of (Sum.inl .inertia))
    (wildSequence n FreeProfinite.of)

/-- The displayed tame and wild relators, together with the separate pro-`p` condition. -/
def relators (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) : Set (Free n) :=
  {freeTameRelator p f n, freeWildRelator p f n s g β a b}

/-- The profinite model with all finite-extension parameters retained. -/
abbrev Carrier (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) : Type :=
  ProPResidual.Quotient p (wild n) (relators p f n s g β a b)

/-- The marked generating family in the model. -/
def generator (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) (i : Generator n) :
    Carrier p f n s g β a b :=
  ProPResidual.mk p (wild n) (relators p f n s g β a b) (FreeProfinite.of i)

/-- All `n + 3` marked elements topologically generate the full profinite model. -/
theorem topologicallyGenerates_range_generator (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) :
    ProCGroups.Generation.TopologicallyGenerates (Set.range (generator p f n s g β a b)) := by
  let π := ProPResidual.mk p (wild n) (relators p f n s g β a b)
  change ProCGroups.Generation.TopologicallyGenerates
    (Set.range (π ∘ (FreeProfinite.of : Generator n → Free n)))
  rw [Set.range_comp]
  exact topologicallyGenerates_image_of_continuousMonoidHom_surjective π
    (ProPResidual.mk_surjective p (wild n) (relators p f n s g β a b))
    (FreeProfinite.topologicallyGenerates_range_of (Generator n))

/-- The normal closure of the wild generating family is pro-`p`. -/
theorem wild_isProP (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) :
    ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range
        (fun i : Fin (n + 1) => generator p f n s g β a b (Sum.inr i)))) := by
  let π := ProPResidual.mk p (wild n) (relators p f n s g β a b)
  have hImage : π '' wild n = Set.range
      (fun i : Fin (n + 1) => generator p f n s g β a b (Sum.inr i)) :=
    (Set.range_comp π (fun i : Fin (n + 1) => FreeProfinite.of (Sum.inr i))).symm
  rw [← hImage]
  exact ProPResidual.closedNormalClosure_image_isProP p (wild n) (relators p f n s g β a b)

/-- The marked tame generators satisfy the relation for residue degree `f`. -/
theorem tame_relation (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) :
    TamePresentation.relator (p ^ f)
      (generator p f n s g β a b (Sum.inl .frobenius))
      (generator p f n s g β a b (Sum.inl .inertia)) = 1 := by
  let π := ProPResidual.mk p (wild n) (relators p f n s g β a b)
  have ht : π (freeTameRelator p f n) = 1 :=
    ProPResidual.mk_relator p (wild n) (relators p f n s g β a b) (Set.mem_insert _ _)
  exact (TamePresentation.map_relator π.toMonoidHom (p ^ f)
    (FreeProfinite.of (Sum.inl .frobenius)) (FreeProfinite.of (Sum.inl .inertia))).symm.trans ht

/-- The full marked family satisfies the exact degree-`n`, depth-`s` wild relator. -/
theorem wild_relation (f n s : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ) :
    wildRelator p f n s g β a b
      (generator p f n s g β a b (Sum.inl .frobenius))
      (generator p f n s g β a b (Sum.inl .inertia))
      (wildSequence n (generator p f n s g β a b)) = 1 := by
  let π := ProPResidual.mk p (wild n) (relators p f n s g β a b)
  have hr : π (freeWildRelator p f n s g β a b) = 1 :=
    ProPResidual.mk_relator p (wild n) (relators p f n s g β a b)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hseq : (fun i => π (wildSequence n FreeProfinite.of i)) =
      wildSequence n (generator p f n s g β a b) := by
    funext i
    exact map_wildSequence π.toMonoidHom n FreeProfinite.of i
  have hmap := map_wildRelator p π f n s g β a b
    (FreeProfinite.of (Sum.inl .frobenius)) (FreeProfinite.of (Sum.inl .inertia))
    (wildSequence n FreeProfinite.of)
  rw [hseq] at hmap
  exact hmap.symm.trans hr

end JannsenWingberg.FiniteExtensionModel
