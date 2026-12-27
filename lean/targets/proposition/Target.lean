import Mathlib

def silvaRangeHingeSum (terms : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (terms.map fun p => p.2 * max (x - p.1) 0).sum

def silvaRangeTotalWeight (terms : List (ℝ × ℝ)) : ℝ :=
  (terms.map Prod.snd).sum

def silvaUpperEnvelope {ι : Type*} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (x : ℝ) : ℝ :=
  lines.sup' hne fun i => slope i * x + offset i

def silvaAffineRange {ι : Type*} (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (x : ℝ) : ℝ :=
  silvaUpperEnvelope lines hne slope offset x - lines.inf' hne (fun i => slope i * x + offset i)

def wishpool_target_prop : Prop :=
  ∀ (ι : Type) (lines : Finset ι) (hne : lines.Nonempty)
    (slope offset : ι → ℝ) (M : ℝ), 0 ≤ M → (∀ i ∈ lines, |slope i| ≤ M) →
    ConvexOn ℝ Set.univ (silvaAffineRange lines hne slope offset) ∧
    ∃ (a b : ℝ) (terms : List (ℝ × ℝ)),
      (∀ p ∈ terms, 0 ≤ p.2) ∧ silvaRangeTotalWeight terms ≤ 4*M ∧
      (∀ x, silvaAffineRange lines hne slope offset x = a + b*x + silvaRangeHingeSum terms x) ∧
      ∀ x, ∃ d ∈ Set.Icc (-(2*M)) (2*M), ∀ y,
        (∀ p ∈ terms, (p.1 ≤ x ↔ p.1 ≤ y)) →
          silvaAffineRange lines hne slope offset y - silvaAffineRange lines hne slope offset x =
            d * (y - x)
