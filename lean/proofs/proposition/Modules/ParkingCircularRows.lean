import ParkingSlackCount

theorem circleRow_len {n s : ℕ} (row : Fin s → Fin (n + 1)) :
    (circlePicks row).length = s := by
  simp only [circlePicks, List.length_map, List.length_ofFn]

theorem circleRow_gaps_len {n k : ℕ} (row : Fin (k + 1) → Fin (n + 1)) :
    (parkingGaps (n + 1) (circlePicks row)).length = k := by
  have h := parkingGaps_length (n + 1) (circlePicks_nonempty (Nat.zero_lt_succ k) row)
  rw [circleRow_len] at h
  omega

theorem circleRow_first {n k : ℕ} (row : Fin (k + 1) → Fin (n + 1)) :
    parkingFirst (circlePicks row) = (row 0).val := by
  simp [circlePicks, parkingFirst, List.ofFn_succ]

theorem circlePicks_injective {n s : ℕ} :
    Function.Injective (circlePicks (n := n) (s := s)) := by
  intro a b he
  funext i
  apply Fin.ext
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) he
  simpa [circlePicks, List.map_ofFn, List.getElem?_ofFn, i.isLt] using h

def circleRow_encode {n k d : ℕ} (row : circleRowFamily n (k + 1) d) :
    Fin (n + 1) × boundedSlacks k (n + 1 - (k + 1) * d) := by
  let gaps := parkingGaps (n + 1) (circlePicks row.val)
  let slacks := gaps.map (fun g => g - d)
  have hlen : slacks.length = k := by simp only [slacks, List.length_map, gaps, circleRow_gaps_len]
  refine ⟨row.val 0, ⟨parkingListEntries slacks hlen, ?_⟩⟩
  rw [← parking_sum_ofFn, parking_list_of_entries]
  have hsum := parking_sum_add d slacks
  have hgap : slacks.map (fun a => a + d) = gaps := parking_sub_add_map d row.2.1
  have ha : gaps.sum + d ≤ n + 1 := row.2.2
  rw [hgap, hlen] at hsum
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem circleRow_encode_injective {n k d : ℕ} :
    Function.Injective (circleRow_encode (n := n) (k := k) (d := d)) := by
  intro a b he
  have haf : parkingFirst (circlePicks a.val) = parkingFirst (circlePicks b.val) := by
    rw [circleRow_first, circleRow_first]
    exact congrArg Fin.val (congrArg Prod.fst he)
  have hsl := congrArg (fun x : Fin (n + 1) × boundedSlacks k (n + 1 - (k + 1) * d) =>
    List.ofFn x.2.val) he
  simp only [circleRow_encode, parking_list_of_entries] at hsl
  have hg : parkingGaps (n + 1) (circlePicks a.val) = parkingGaps (n + 1) (circlePicks b.val) := by
    have he' := congrArg (List.map (fun x : ℕ => x + d)) hsl
    rw [parking_sub_add_map d a.2.1, parking_sub_add_map d b.2.1] at he'
    exact he'
  apply Subtype.ext
  apply circlePicks_injective
  rw [← circleRebuild_inverse (circlePicks_nonempty (Nat.zero_lt_succ k) a.val) (circlePicks_bound a.val),
    haf, hg, circleRebuild_inverse (circlePicks_nonempty (Nat.zero_lt_succ k) b.val) (circlePicks_bound b.val)]

theorem circleRow_encode_surjective {n k d : ℕ} (hd : 0 < d) (hf : (k + 1) * d ≤ n + 1) :
    Function.Surjective (circleRow_encode (n := n) (k := k) (d := d)) := by
  rintro ⟨anchor, slack⟩
  let slacks := List.ofFn slack.val
  let gaps := slacks.map (fun x => x + d)
  have hsl : slacks.sum ≤ n + 1 - (k + 1) * d := (parking_sum_ofFn slack.val).trans_le slack.2
  have hlen : gaps.length = k := by simp only [gaps, slacks, List.length_map, List.length_ofFn]
  have hsum : gaps.sum + d ≤ n + 1 := by
    change (slacks.map (fun x => x + d)).sum + d ≤ n + 1
    rw [parking_sum_add]
    have hl : slacks.length = k := List.length_ofFn
    rw [hl]
    rw [Nat.add_mul, Nat.one_mul] at hf hsl
    omega
  have hlt : ∀ g ∈ gaps, g < n + 1 := by
    intro g hg
    have h := List.le_sum_of_mem hg
    omega
  let picks := circleRebuild (n + 1) anchor.val gaps
  have hpLen : picks.length = k + 1 := by rw [circleRebuild_length, hlen]
  have hpBound := circleRebuild_bound anchor.isLt gaps
  let row : Fin (k + 1) → Fin (n + 1) := fun i =>
    ⟨parkingListEntries picks hpLen i, hpBound _ (List.getElem_mem (by rw [hpLen]; exact i.isLt))⟩
  have hpicks : circlePicks row = picks := by
    simp only [circlePicks, List.map_ofFn]
    exact parking_list_of_entries picks hpLen
  have hgaps : parkingGaps (n + 1) (circlePicks row) = gaps := by
    rw [hpicks, circleRebuild_gaps anchor.isLt hlt]
  have had : circleAdmissible (n + 1) d (circlePicks row) := by
    unfold circleAdmissible
    rw [hgaps]
    exact ⟨fun g hg => by obtain ⟨off, _, rfl⟩ := List.mem_map.mp hg; omega, hsum⟩
  refine ⟨⟨row, had⟩, ?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (row 0).val = anchor.val
    rw [← circleRow_first, hpicks]
    exact circleRebuild_first _ _ _
  · apply Subtype.ext
    apply List.ofFn_inj.mp
    change List.ofFn (circleRow_encode (⟨row, had⟩ : circleRowFamily n (k + 1) d)).2.val = slacks
    simp only [circleRow_encode, parking_list_of_entries]
    rw [hgaps]
    simp only [gaps, List.map_map]
    conv_rhs => rw [← List.map_id (l := slacks)]
    apply List.map_congr_left
    intro x _
    exact Nat.add_sub_cancel x d

theorem circleRowFamily_card {n k d : ℕ} (hd : 0 < d) (hf : (k + 1) * d ≤ n + 1) :
    Nat.card (circleRowFamily n (k + 1) d) =
      (n + 1) * (n + 1 - (k + 1) * d + k).choose k := by
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨circleRow_encode_injective, circleRow_encode_surjective hd hf⟩),
    Nat.card_prod, Nat.card_fin, boundedSlacks_card]

noncomputable def circularParkingFormula (n s d : ℕ) : ℕ :=
  if s * d ≤ n + 1 then
    (n + 1) ^ (n - 1) * ((n + 1 - s * d + s - 1).choose (s - 1)) ^ n
  else 0

theorem circleVacancyFamily_card {n s d : ℕ} (hn : 0 < n) (hs : 0 < s) (hd : 0 < d)
    (j : Fin (n + 1)) :
    Nat.card (circleVacancyFamily s d j) = circularParkingFormula n s d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have hcount := circleCount_times_spots (s := k + 1) (d := d) hs j
  unfold circularParkingFormula
  by_cases hf : (k + 1) * d ≤ n + 1
  · rw [circleRowFamily_card hd hf, mul_pow] at hcount
    rw [ite_eq_left hf]
    have hsub : n + 1 - (k + 1) * d + (k + 1) - 1 = n + 1 - (k + 1) * d + k := by omega
    rw [hsub, Nat.succ_sub_one]
    apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ n)
    rw [hcount, ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  · rw [ite_eq_right hf]
    have he : IsEmpty (circleRowFamily n (k + 1) d) :=
      ⟨fun row => hf (circleRowFamily_feasible row)⟩
    have hzero : Nat.card (circleRowFamily n (k + 1) d) = 0 := by simp
    rw [hzero, zero_pow (Nat.ne_of_gt hn)] at hcount
    exact (Nat.mul_eq_zero.mp hcount).resolve_left (Nat.succ_ne_zero n)
