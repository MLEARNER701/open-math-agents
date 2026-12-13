import FormalConjectures.OEIS.«331631»

/-!
The tripling construction enumerates every positive integer exactly once.
A power of three is one modulo `10^(digits 10 s).length`, so some positive
power ends in the seed's digits. Keeping each prefix closed under dividing
multiples of three by three guarantees no repetitions.

Shortened from the merged proof (pull requests 851 and 91914): the facts about the
least missing seed are stated once (`seed_spec`), the closure invariant is inlined,
and the strict growth of the seeds comes from `Nat.find_min'` instead of a case split.
-/

namespace OMA.Tripling

open OeisA331631

/-- Every seed stops: `s * 3 ^ φ(d)` with `d = 10 ^ (number of digits of s)` ends in the digits of `s`. -/
lemma exists_stop (s : ℕ) : ∃ e, StopsAt s e := by
  classical
  let d := 10 ^ (Nat.digits 10 s).length
  have hm : s ≡ s * 3 ^ d.totient [MOD d] := by
    simpa using (Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 10))).symm.mul_left s
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_mul_of_pos_right _ (by positivity))).1 hm
  have hex : ∃ e, 0 < e ∧ ContainsSeed s (s * 3 ^ e) :=
    ⟨d.totient, Nat.totient_pos.2 (by positivity), by
      rw [ContainsSeed, hu, ← Nat.digits_append_digits (by decide)]
      exact (List.prefix_append _ _).isInfix⟩
  exact ⟨_, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ hj hlt hc => Nat.find_min hex hlt ⟨hj, hc⟩⟩

noncomputable def stop (s : ℕ) := (exists_stop s).choose

lemma missing_exists (l : List ℕ) : ∃ s, 0 < s ∧ s ∉ l :=
  ⟨l.sum + 1, by omega, fun h => by have := List.le_sum_of_mem h; omega⟩

/-- The least positive number missing from `l`. -/
def seed (l : List ℕ) := Nat.find (missing_exists l)

lemma seed_spec (l : List ℕ) : 0 < seed l ∧ seed l ∉ l := Nat.find_spec (missing_exists l)

lemma mem_of_lt_seed (l : List ℕ) {k : ℕ} (hk : 0 < k) (hlt : k < seed l) : k ∈ l :=
  Classical.byContradiction fun h => Nat.find_min (missing_exists l) hlt ⟨hk, h⟩

/-- The first `b` complete blocks. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | b + 1 => history b ++ blockValues (seed (history b)) (stop (seed (history b)))

/-- In a list closed under dividing multiples of three by three, `s * 3 ^ j ∈ l` gives `s ∈ l`. -/
lemma peel {l : List ℕ} (hc : ∀ k, k * 3 ∈ l → k ∈ l) (s : ℕ) : ∀ j, s * 3 ^ j ∈ l → s ∈ l
  | 0, h => by simpa using h
  | j + 1, h => peel hc s j (hc _ (by simpa [pow_succ, Nat.mul_assoc] using h))

/-- Each history is closed under dividing multiples of three by three, and has no repetitions:
a new block cannot meet the old history, since its seed would then be in it already. -/
lemma history_good (b : ℕ) : (∀ k, k * 3 ∈ history b → k ∈ history b) ∧ (history b).Nodup := by
  induction b with
  | zero => simp [history]
  | succ b ih =>
    have ⟨hp, hn⟩ := seed_spec (history b)
    refine ⟨fun k hk => ?_, List.nodup_append.2 ⟨ih.2, List.Nodup.map (fun i j h => Nat.pow_right_injective
      (by decide) (Nat.eq_of_mul_eq_mul_left hp h)) List.nodup_range, fun a ha _ hb e => ?_⟩⟩
    · simp only [history, List.mem_append, blockValues, List.mem_map, List.mem_range] at hk ⊢
      rcases hk with h | ⟨_ | j, hj, e⟩
      · exact .inl (ih.1 _ h)
      · -- `k * 3` is the seed, so `k` is a smaller positive number: it is in the old history.
        simp only [pow_zero, mul_one] at e
        exact .inl (mem_of_lt_seed _ (by omega) (by omega))
      · rw [pow_succ, ← Nat.mul_assoc] at e
        exact .inr ⟨j, by omega, by omega⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hb
      exact hn (peel ih.1 _ j (e ▸ ha))

lemma hist_prefix {b c : ℕ} (h : b ≤ c) : history b <+: history c := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans ⟨_, rfl⟩

lemma len_ge (b : ℕ) : b ≤ (history b).length := by
  induction b <;> simp [history, block_values_length]
  omega

/-- The sequence: term `n` read from a history long enough to contain it. -/
noncomputable def term (n : ℕ) := (history (n + 1))[n]'(by have := len_ge (n + 1); omega)

lemma agrees (b i : ℕ) (hi : i < (history b).length) : term i = (history b)[i] :=
  (le_total (i + 1) b).elim (fun h => (hist_prefix h).getElem _) fun h => ((hist_prefix h).getElem _).symm

lemma at_offset (b j : ℕ) (hj : j ≤ stop (seed (history b))) :
    term ((history b).length + j) = seed (history b) * 3 ^ j := by
  rw [agrees (b + 1) _ (by simp [history, block_values_length]; omega)]
  simp [history, blockValues]

/-- The seeds grow strictly: the next seed is missing from a longer list, and differs from the
current seed, which the next block contains. -/
lemma lt_seed : ∀ b, b < seed (history b)
  | 0 => (seed_spec _).1
  | b + 1 => by
    have ⟨hp, hn⟩ := seed_spec (history (b + 1))
    have := lt_seed b
    have : seed (history b) ≤ _ := Nat.find_min' _ ⟨hp, fun h => hn (List.mem_append_left _ h)⟩
    have : seed (history b) ∈ history (b + 1) :=
      List.mem_append_right _ (List.mem_map.2 ⟨0, by simp, by simp⟩)
    have := ne_of_mem_of_not_mem this hn
    omega

end OMA.Tripling

open OMA.Tripling OeisA331631 in
theorem OMA.solution : type_of% @OeisA331631.conjecture := by
  refine ⟨term, ⟨fun b => (history b).length, fun b => stop (seed (history b)), rfl, fun b => ?_⟩,
    fun i j h => ?_, fun k hk => ?_⟩
  · have first : term (history b).length = seed (history b) := by simpa using at_offset b 0 (Nat.zero_le _)
    simp only [first]
    refine ⟨⟨⟨(seed_spec _).1, fun i hi heq =>
        (seed_spec _).2 (heq ▸ agrees b i hi ▸ List.getElem_mem _)⟩,
      fun k hk => Nat.find_min' (missing_exists _) ⟨hk.1, fun hm => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        exact hk.2 i hi (agrees b i hi)⟩⟩,
      (exists_stop _).choose_spec, at_offset b, by simp [history, block_values_length]; omega⟩
  · -- injective: both terms sit in one history without repetitions
    have := len_ge (i + j + 1)
    exact (history_good _).2.getElem_inj_iff.1
      ((agrees _ i (by omega)).symm.trans (h.trans (agrees (i + j + 1) j (by omega))))
  · -- surjective: `k` is below the `k`-th seed, so it is in the `k`-th history
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (mem_of_lt_seed (history k) hk (lt_seed k))
    exact ⟨i, (agrees k i hi).trans h⟩
