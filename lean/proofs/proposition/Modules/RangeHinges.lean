import Target

namespace Hinge

variable {ι : Type} {S : Finset ι} (s c : ι → ℝ)

theorem represent (S : Finset ι) (hn : S.Nonempty) (M : ℝ)
    (bound : ∀ i ∈ S, |s i| ≤ M) :
    ∃ (a b : ℝ) (L : List (ℝ × ℝ)), -M ≤ b ∧ (∃ k ∈ S, b = s k) ∧ (∀ i ∈ S, b ≤ s i) ∧
      (∀ p ∈ L, 0 ≤ p.2) ∧ b + silvaRangeTotalWeight L ≤ M ∧
      ∀ x, silvaUpperEnvelope S hn s c x = a + b*x + silvaRangeHingeSum L x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨u, hu, low⟩ := S.exists_min_image s hn
    obtain ⟨i, hi, best⟩ := (S.filter (fun k => s k = s u)).exists_max_image c
      ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    obtain ⟨hi, ei⟩ := Finset.mem_filter.mp hi
    have hmin (k) (hk : k ∈ S) : s i ≤ s k := ei ▸ low k hk
    have tie (k) (hk : k ∈ S) (he : s k = s i) : c k ≤ c i :=
      best k (Finset.mem_filter.mpr ⟨hk, he.trans ei⟩)
    obtain ⟨lb, ub⟩ := abs_le.mp (bound i hi)
    let T := S.filter (fun k => s i < s k)
    by_cases ht : T.Nonempty
    · let cut := fun k => (c i - c k) / (s k - s i)
      obtain ⟨j, hj, first⟩ := T.exists_min_image cut ht
      obtain ⟨hjS, hjgt⟩ := Finset.mem_filter.mp hj
      let t := cut j
      have hit : s j * t + c j = s i * t + c i := by
        have hh : t * (s j - s i) = c i - c j := div_mul_cancel₀ _ (sub_ne_zero.mpr hjgt.ne')
        linarith
      have touch (k) (hk : k ∈ S) : s k * t + c k ≤ s i * t + c i := by
        rcases (hmin k hk).eq_or_lt with he | hl
        · rw [he]; exact add_le_add_right (tie k hk he.symm) _
        · have h : t ≤ (c i - c k) / (s k - s i) :=
            first k (Finset.mem_filter.mpr ⟨hk, hl⟩)
          linarith [(le_div_iff₀ (sub_pos.mpr hl)).mp h]
      let R := S.filter (fun k => s j ≤ s k)
      have hjR : j ∈ R := Finset.mem_filter.mpr ⟨hjS, le_rfl⟩
      have ss : R ⊆ S := Finset.filter_subset _ _
      have strict : R ⊂ S := (Finset.ssubset_iff_of_subset ss).mpr
        ⟨i, hi, fun h => hjgt.not_ge (Finset.mem_filter.mp h).2⟩
      have hr : R.Nonempty := ⟨j, hjR⟩
      obtain ⟨a, b, L, _, ⟨k, hk, be⟩, lo, pos, mass, rep⟩ := ih R strict hr (fun k hk => bound k (ss hk))
      refine ⟨a + (s j - s i) * t, s i, (t, s j - s i) :: L, lb, ⟨i, hi, rfl⟩, hmin, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact sub_nonneg.mpr hjgt.le
        · exact pos p h
      · have hbj : s j ≤ b := be.symm ▸ (show s j ≤ s k from (Finset.mem_filter.mp hk).2)
        simp only [silvaRangeTotalWeight, List.map_cons, List.sum_cons] at mass ⊢
        linarith
      · have hb : b = s j := le_antisymm (lo j hjR) (by rw [be]; exact (Finset.mem_filter.mp hk).2)
        rw [hb] at rep
        intro x
        simp only [silvaRangeHingeSum, List.map_cons, List.sum_cons] at rep ⊢
        by_cases hx : x ≤ t
        · have left : silvaUpperEnvelope S hn s c x = s i * x + c i := by
            apply le_antisymm _ (Finset.le_sup' (fun k => s k * x + c k) hi)
            apply Finset.sup'_le
            intro k hk
            nlinarith only [touch k hk, mul_nonneg (sub_nonneg.mpr (hmin k hk)) (sub_nonneg.mpr hx)]
          have right : silvaUpperEnvelope R hr s c x = s j * x + c j := by
            apply le_antisymm _ (Finset.le_sup' (fun k => s k * x + c k) hjR)
            apply Finset.sup'_le
            intro k hk
            have hle : s j ≤ s k := (Finset.mem_filter.mp hk).2
            nlinarith only [touch k (ss hk), hit, mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hx)]
          rw [left, max_eq_right (sub_nonpos.mpr hx)]
          linarith only [hit, right, rep x]
        · have eq : silvaUpperEnvelope S hn s c x = silvaUpperEnvelope R hr s c x := by
            apply le_antisymm
            · apply Finset.sup'_le
              intro k hk
              by_cases h : s j ≤ s k
              · exact Finset.le_sup' (fun k => s k * x + c k) (Finset.mem_filter.mpr ⟨hk, h⟩)
              · apply le_trans _ (Finset.le_sup' (fun k => s k * x + c k) hjR)
                nlinarith only [touch k hk, hit, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
                  (sub_nonneg.mpr (le_of_not_ge hx))]
            · apply Finset.sup'_le
              exact fun k hk => Finset.le_sup' (fun k => s k * x + c k) (ss hk)
          rw [eq, rep, max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]
          ring
    · refine ⟨c i, s i, [], lb, ⟨i, hi, rfl⟩, hmin, by simp, by simpa [silvaRangeTotalWeight] using ub, ?_⟩
      intro x
      simp only [silvaRangeHingeSum, List.map_nil, List.sum_nil, add_zero, add_comm (c i)]
      apply le_antisymm _ (Finset.le_sup' (fun k => s k * x + c k) hi)
      apply Finset.sup'_le
      intro k hk
      have e : s k = s i := le_antisymm (le_of_not_gt fun h => ht ⟨k, Finset.mem_filter.mpr ⟨hk,h⟩⟩)
        (hmin k hk)
      rw [e]
      exact add_le_add_right (tie k hk e) _


theorem piece (L : List (ℝ × ℝ)) (h : ∀ p ∈ L, 0 ≤ p.2) (x : ℝ) :
    ∃ d, 0 ≤ d ∧ d ≤ silvaRangeTotalWeight L ∧ ∀ y : ℝ,
      (∀ p ∈ L, (p.1 ≤ x ↔ p.1 ≤ y)) →
      silvaRangeHingeSum L y - silvaRangeHingeSum L x = d * (y-x) := by
  induction L with
  | nil => exact ⟨0, by simp [silvaRangeTotalWeight, silvaRangeHingeSum]⟩
  | cons p L ih =>
    obtain ⟨d, hd, hd', eq⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hw := h p (by simp)
    simp only [silvaRangeTotalWeight, silvaRangeHingeSum, List.map_cons, List.sum_cons] at *
    by_cases hx : p.1 ≤ x
    · refine ⟨p.2 + d, add_nonneg hw hd, by linarith, fun y hy => ?_⟩
      rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr ((hy p (by simp)).mp hx))]
      linarith only [eq y (fun q hq => hy q (List.mem_cons_of_mem _ hq))]
    · refine ⟨d, hd, by linarith, fun y hy => ?_⟩
      have hn := (hy p (by simp)).not.mp hx
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)), max_eq_right (sub_nonpos.mpr (le_of_not_ge hn))]
      linarith only [eq y (fun q hq => hy q (List.mem_cons_of_mem _ hq))]

theorem envelope_convex (hn : S.Nonempty) :
    ConvexOn ℝ Set.univ (silvaUpperEnvelope S hn s c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, silvaUpperEnvelope]
  apply Finset.sup'_le
  intro i hi
  have h₁ := mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => s j * x + c j) hi) ha
  have h₂ := mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => s j * y + c j) hi) hb
  linarith only [h₁, h₂, congrArg (fun r => r * c i) hab]

theorem finish (hn : S.Nonempty) (M : ℝ) (bound : ∀ i ∈ S, |s i| ≤ M) :
    ConvexOn ℝ Set.univ (silvaAffineRange S hn s c) ∧
    ∃ (a b : ℝ) (terms : List (ℝ × ℝ)),
      (∀ p ∈ terms, 0 ≤ p.2) ∧ silvaRangeTotalWeight terms ≤ 4*M ∧
      (∀ x, silvaAffineRange S hn s c x = a + b*x + silvaRangeHingeSum terms x) ∧
      ∀ x, ∃ d ∈ Set.Icc (-(2*M)) (2*M), ∀ y,
        (∀ p ∈ terms, (p.1 ≤ x ↔ p.1 ≤ y)) →
          silvaAffineRange S hn s c y - silvaAffineRange S hn s c x = d * (y - x) := by
  let P := S ×ˢ S
  let u := fun p : ι × ι => s p.1 - s p.2
  let v := fun p : ι × ι => c p.1 - c p.2
  have hp : P.Nonempty := hn.product hn
  have he : silvaAffineRange S hn s c = silvaUpperEnvelope P hp u v := by
    funext x
    let f := fun k => s k * x + c k
    change S.sup' hn f - S.inf' hn f = P.sup' hp _
    apply le_antisymm
    · obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_sup' hn f
      obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_inf' hn f
      rw [ei, ej]
      have hij : (i,j) ∈ P := Finset.mem_product.mpr ⟨hi,hj⟩
      apply le_trans _ (Finset.le_sup' (fun p => u p * x + v p) hij)
      exact le_of_eq (by simp only [f,u,v]; ring)
    · apply Finset.sup'_le
      intro p h
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
      have hle := sub_le_sub (Finset.le_sup' f hi) (Finset.inf'_le f hj)
      exact le_trans (le_of_eq (by simp only [f,u,v]; ring)) hle
  rw [he]
  have bd : ∀ p ∈ P, |u p| ≤ 2*M := by
    intro p h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact (abs_sub _ _).trans (by linarith [bound _ hi, bound _ hj])
  obtain ⟨a,b,L,lb,_,_,pos,mass,rep⟩ := represent u v P hp (2*M) bd
  refine ⟨envelope_convex u v hp, a,b,L,pos,by linarith,rep,fun x => ?_⟩
  obtain ⟨d,hd,hd',eq⟩ := piece L pos x
  refine ⟨b+d, ⟨by linarith,by linarith⟩,fun y hy => ?_⟩
  rw [rep, rep]
  linarith only [eq y hy]

end Hinge
