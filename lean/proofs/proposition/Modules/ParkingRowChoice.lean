import ParkingPositions

theorem parkingPairwise_of_adjacent {picks : List ℕ}
    (h : ∀ p ∈ parkingAdjacent picks, p.1 < p.2) :
    picks.Pairwise (· < ·) := by
  induction picks with
  | nil => exact .nil
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      have hab : a < b := h (a,b) (List.mem_cons_self ..)
      have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      exact List.pairwise_cons.mpr ⟨fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp ht).1 c hcr), ht⟩

theorem parkingChoice_eq_some_iff_sorted {trace : List (Option ℕ)} {attempts : List ℕ}
    (ho : attempts.Pairwise (· < ·)) {rank : ℕ} (hf : some rank ∉ trace) :
    parkingChoice trace attempts = some rank ↔
      rank ∈ attempts ∧ ∀ a ∈ attempts, a < rank → some a ∈ trace := by
  unfold parkingChoice
  rw [List.find?_eq_some_iff_append]
  have hfree : (!trace.contains (some rank)) = true := by simpa using hf
  rw [hfree]
  simp only [List.contains_eq_mem, Bool.not_not, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨before, after, rfl, hbefore⟩
    refine ⟨List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
    intro a ha hlt
    rcases List.mem_append.mp ha with h | h
    · exact hbefore a h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (Nat.lt_irrefl _ hlt).elim
      · have hgt := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 a h
        exact (Nat.lt_asymm hlt hgt).elim
  · rintro ⟨hm, hbefore⟩
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hm
    refine ⟨before, after, rfl, ?_⟩
    intro a ha
    apply hbefore a (List.mem_append_left _ ha)
    exact (List.pairwise_append.mp ho).2.2 a ha _ (List.mem_cons_self ..)

theorem streetScan_mem {m last a : ℕ} :
    a ∈ (List.range (m - last)).map (fun off => last + off) ↔ last ≤ a ∧ a < m := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨off, ho, rfl⟩
    omega
  · intro h
    exact ⟨a - last, by omega, by omega⟩

theorem streetScan_pairwise (m last : ℕ) :
    ((List.range (m - last)).map (fun off => last + off)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_left h _)

theorem streetChoice_iff {m : ℕ} {trace : List (Option ℕ)} {picks : List ℕ}
    (ho : picks.Pairwise (· < ·)) {rank : ℕ} (hf : some rank ∉ trace) (hm : rank < m) :
    parkingChoice trace (streetAttempts m picks) = some rank ↔
      (rank ∈ picks ∧ ∀ a ∈ picks, a < rank → some a ∈ trace) ∨
      ((∀ a ∈ picks, some a ∈ trace) ∧ parkingLast picks ≤ rank ∧
        ∀ a, parkingLast picks ≤ a → a < rank → some a ∈ trace) := by
  have hp := parkingChoice_eq_some_iff_sorted ho hf
  have hnone : parkingChoice trace picks = none ↔ ∀ a ∈ picks, some a ∈ trace := by
    simp [parkingChoice, List.find?_eq_none]
  let scan := (List.range (m - parkingLast picks)).map (fun off => parkingLast picks + off)
  have hc : parkingChoice trace (streetAttempts m picks) =
      (parkingChoice trace picks).or (parkingChoice trace scan) := by
    exact List.find?_append
  have hscan := parkingChoice_eq_some_iff_sorted (trace := trace)
    (streetScan_pairwise m (parkingLast picks)) hf
  rw [hc]
  have he : ((parkingChoice trace picks).or (parkingChoice trace scan) = some rank) ↔
      parkingChoice trace picks = some rank ∨
        (parkingChoice trace picks = none ∧ parkingChoice trace scan = some rank) := by
    cases parkingChoice trace picks <;> simp
  rw [he, hp, hnone, hscan]
  simp only [streetScan_mem, hm, and_true]
  constructor
  · rintro (h | ⟨ha, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, hb, fun a ha' hlt => hc a ⟨ha', hlt.trans hm⟩ hlt⟩
  · rintro (h | ⟨ha, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, hb, fun a ha' => hc a ha'.1⟩
