import ParkingStreetCount

theorem circleAttempts_full {m : ℕ} {picks : List ℕ}
    (hl : parkingLast picks < m) : ∀ a < m, a ∈ circleAttempts m picks := by
  intro a ha
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨cutCoordinate m (parkingLast picks) a, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact lift_cut_coordinate hl ha

theorem parkingChoice_exists_of_full {m : ℕ} {trace : List (Option ℕ)} {attempts : List ℕ}
    (ht : trace.length < m) (ha : ∀ a < m, a ∈ attempts) :
    parkingChoice trace attempts ≠ none := by
  intro he
  have hmem : ∀ a < m, some a ∈ trace := by
    intro a hab
    have hn := List.find?_eq_none.mp he a (ha a hab)
    simpa using hn
  have hsub : (Finset.range m).image some ⊆ trace.toFinset := by
    intro x hx
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hmem a (Finset.mem_range.mp ha'))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective ℕ), Finset.card_range] at hcard
  exact (Nat.not_le_of_lt ht) (hcard.trans (List.toFinset_card_le trace))

theorem parkingFold_circular_success {m : ℕ} {queues : List (List ℕ)}
    {trace : List (Option ℕ)} (hn : none ∉ trace) (ht : trace.length + queues.length < m)
    (hq : ∀ row ∈ queues, ∀ a < m, a ∈ row) :
    none ∉ queues.foldl parkingStep trace := by
  induction queues generalizing trace with
  | nil => exact hn
  | cons row rest ih =>
    have hchoice := parkingChoice_exists_of_full (by simp at ht; omega : trace.length < m)
      (hq row (List.mem_cons_self ..))
    apply ih
    · simp [parkingStep, hn, Ne.symm hchoice]
    · simp only [parkingStep, List.length_append, List.length_singleton]
      simp only [List.length_cons] at ht
      omega
    · exact fun r hr => hq r (List.mem_cons_of_mem _ hr)

theorem circleRun_success {n s : ℕ} (hs : 0 < s) (prefs : Fin n → Fin s → Fin (n + 1)) :
    none ∉ circleRun prefs := by
  apply parkingFold_circular_success (m := n + 1)
  · simp
  · simp
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact circleAttempts_full (circlePicks_bound _ _
      (parkingLast_mem (circlePicks_nonempty hs _)))

theorem circleRun_bound {n s : ℕ} {prefs : Fin n → Fin s → Fin (n + 1)} {a : ℕ}
    (ha : some a ∈ circleRun prefs) : a < n + 1 := by
  rcases parkingFold_mem ha with he | ⟨row, hrow, hamem⟩
  · simp at he
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact circleAttempts_bound (Nat.zero_lt_succ n) (circlePicks_bound (prefs i)) a hamem

theorem circleRun_vacancy {n s : ℕ} (hs : 0 < s) (prefs : Fin n → Fin s → Fin (n + 1)) :
    ∃! j : Fin (n + 1), some j.val ∉ circleRun prefs := by
  classical
  let occupied := (circleRun prefs).toFinset
  let all := (Finset.range (n + 1)).image some
  have hsub : occupied ⊆ all := by
    intro x hx
    have hm := List.mem_toFinset.mp hx
    cases x with
    | none => exact (circleRun_success hs prefs hm).elim
    | some a => exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (circleRun_bound hm), rfl⟩
  have hnodup : (circleRun prefs).Nodup := parkingFold_nodup (by simp) (circleRun_success hs prefs)
  have hcard : occupied.card = n := by
    change (circleRun prefs).toFinset.card = n
    rw [List.toFinset_card_of_nodup hnodup]
    simp [circleRun, parkingRun_length]
  have hall : all.card = n + 1 := by
    change ((Finset.range (n + 1)).image some).card = n + 1
    rw [Finset.card_image_of_injective _ (Option.some_injective ℕ), Finset.card_range]
  have hdiff := Finset.card_sdiff_of_subset hsub
  rw [hcard, hall, Nat.add_sub_cancel_left] at hdiff
  obtain ⟨x, hx, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hdiff
  have hxrange := (Finset.mem_sdiff.mp hx).1
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxrange
  refine ⟨⟨a, Finset.mem_range.mp ha⟩, ?_, ?_⟩
  · exact fun h => (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
  · intro b hb
    apply Fin.ext
    apply Option.some.inj
    apply huniq (some b.val)
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨b.val, Finset.mem_range.mpr b.isLt, rfl⟩,
        fun h => hb (List.mem_toFinset.mp h)⟩

theorem cut_coordinate_preserves_distance {m j a b : ℕ} (hj : j < m) (ha : a < m) (hb : b < m) :
    cutCoordinate m (cutCoordinate m j a) (cutCoordinate m j b) = cutCoordinate m a b := by
  have hranka : cutCoordinate m j a < m := Nat.mod_lt _ (by omega)
  have hgap : cutCoordinate m a b < m := Nat.mod_lt _ (by omega)
  have h := cut_coordinate_advance (offset := cutCoordinate m a b) hj ha
  change cutCoordinate m j (liftCoordinate m a (cutCoordinate m a b)) =
    liftCoordinate m (cutCoordinate m j a) (cutCoordinate m a b) at h
  rw [lift_cut_coordinate ha hb] at h
  rw [h, cut_lift_coordinate hranka hgap]

theorem circleGaps_rotate {m j : ℕ} (hj : j < m) {picks : List ℕ}
    (hp : ∀ a ∈ picks, a < m) :
    parkingGaps m (picks.map (cutCoordinate m j)) = parkingGaps m picks := by
  simp only [parkingGaps, parkingAdjacent_map, List.map_map]
  apply List.map_congr_left
  intro pair h
  have hm := parkingAdjacent_mem h
  exact cut_coordinate_preserves_distance hj (hp _ hm.1) (hp _ hm.2)
