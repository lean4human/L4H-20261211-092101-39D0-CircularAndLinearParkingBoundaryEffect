import CutTrajectories

def parkingLast (picks : List ℕ) : ℕ := picks.getLast?.getD 0

def circleAttempts (m : ℕ) (picks : List ℕ) : List ℕ :=
  picks ++ (List.range m).map (fun off => (parkingLast picks + off) % m)

def streetAttempts (m : ℕ) (picks : List ℕ) : List ℕ :=
  picks ++ (List.range (m - parkingLast picks)).map (fun off => parkingLast picks + off)

theorem parkingLast_map {f : ℕ → ℕ} {picks : List ℕ} (hne : picks ≠ []) :
    parkingLast (picks.map f) = f (parkingLast picks) := by
  unfold parkingLast
  rw [List.getLast?_map]
  have h := hne ∘ List.getLast?_eq_none_iff.mp
  cases he : picks.getLast? with
  | none => exact (h he).elim
  | some last => rfl

theorem parkingLast_mem {picks : List ℕ} (hne : picks ≠ []) : parkingLast picks ∈ picks := by
  unfold parkingLast
  cases h : picks.getLast? with
  | none => exact (hne (List.getLast?_eq_none_iff.mp h)).elim
  | some a => exact List.mem_of_mem_getLast? (by simp [h])

theorem circleAttempts_bound {m : ℕ} (hm : 0 < m) {picks : List ℕ}
    (hp : ∀ a ∈ picks, a < m) : ∀ a ∈ circleAttempts m picks, a < m := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hp _ h
  · obtain ⟨off, _, rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ hm

theorem cut_circleAttempts {m vacancy : ℕ} (hj : vacancy < m) {picks : List ℕ}
    (hne : picks ≠ []) (hp : ∀ a ∈ picks, a < m) :
    (circleAttempts m picks).map (cutCoordinate m vacancy) =
      circleAttempts m (picks.map (cutCoordinate m vacancy)) := by
  simp only [circleAttempts, List.map_append, List.map_map, parkingLast_map hne]
  congr 1
  apply List.map_congr_left
  intro off _
  exact cut_coordinate_advance hj (hp _ (parkingLast_mem hne))

theorem circle_scan_split {m last : ℕ} (hl : 0 < last) (hm : last < m) :
    ∃ after, (List.range m).map (fun off => (last + off) % m) =
      (List.range (m - last)).map (fun off => last + off) ++ 0 :: after := by
  have hsplit : List.range m =
      List.range (m - last) ++ List.range' (m - last) last := by
    rw [List.range_eq_range', List.range_eq_range' (n := m - last)]
    calc
      _ = List.range' 0 ((m - last) + last) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by simpa only [Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := m - last) (n := last)).symm
  have hfirst : (List.range (m - last)).map (fun off => (last + off) % m) =
      (List.range (m - last)).map (fun off => last + off) := by
    apply List.map_congr_left
    intro off ho
    have h := List.mem_range.mp ho
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨tailLen, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  rw [hsplit, List.map_append, hfirst, List.range'_succ, List.map_cons]
  have hzero : (tailLen.succ + (m - tailLen.succ)) % m = 0 := by
    rw [show tailLen.succ + (m - tailLen.succ) = m by omega, Nat.mod_self]
  rw [hzero]
  exact ⟨_, rfl⟩

theorem circleAttempts_split {m : ℕ} {picks : List ℕ}
    (hl : 0 < parkingLast picks) (hm : parkingLast picks < m) :
    ∃ after, circleAttempts m picks = streetAttempts m picks ++ 0 :: after := by
  obtain ⟨after, he⟩ := circle_scan_split hl hm
  exact ⟨after, by simp only [circleAttempts, streetAttempts, he, List.append_assoc]⟩

theorem streetAttempts_pos {m : ℕ} {picks : List ℕ}
    (hne : picks ≠ []) (hp : ∀ a ∈ picks, 0 < a) :
    ∀ a ∈ streetAttempts m picks, 0 < a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hp a h
  · obtain ⟨off, _, rfl⟩ := List.mem_map.mp h
    have hl := hp _ (parkingLast_mem hne)
    omega

theorem parkingFold_mem {queues : List (List ℕ)} {trace : List (Option ℕ)} {a : ℕ}
    (ha : some a ∈ queues.foldl parkingStep trace) :
    some a ∈ trace ∨ ∃ row ∈ queues, a ∈ row := by
  induction queues generalizing trace with
  | nil => exact Or.inl ha
  | cons row rest ih =>
    rcases ih ha with ht | ⟨q, hq, ha⟩
    · change some a ∈ trace ++ [parkingChoice trace row] at ht
      rcases List.mem_append.mp ht with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨row, List.mem_cons_self ..,
          parkingChoice_mem (List.mem_singleton.mp hm).symm⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, ha⟩

theorem parkingRun_cut {m vacancy : ℕ} (hj : vacancy < m) {rows : List (List ℕ)}
    (hrows : ∀ picks ∈ rows, picks ≠ [] ∧
      ∀ a ∈ picks, a < m ∧ 0 < cutCoordinate m vacancy a)
    (hgood :
      (none ∉ parkingRun (rows.map (circleAttempts m)) ∧
        some vacancy ∉ parkingRun (rows.map (circleAttempts m))) ∨
      none ∉ parkingRun
        (rows.map (fun picks => streetAttempts m (picks.map (cutCoordinate m vacancy))))) :
    (parkingRun (rows.map (circleAttempts m))).map (Option.map (cutCoordinate m vacancy)) =
      parkingRun (rows.map (fun picks => streetAttempts m (picks.map (cutCoordinate m vacancy)))) := by
  have hbounded : ∀ attempts ∈ rows.map (circleAttempts m), ∀ a ∈ attempts, a < m := by
    intro row hr
    obtain ⟨picks, hp, rfl⟩ := List.mem_map.mp hr
    exact circleAttempts_bound (by omega) (fun a ha => ((hrows _ hp).2 _ ha).1)
  rw [← parkingRun_map_cut hj hbounded]
  let ranks := rows.map (List.map (cutCoordinate m vacancy))
  have hrot : (rows.map (circleAttempts m)).map (List.map (cutCoordinate m vacancy)) =
      ranks.map (circleAttempts m) := by
    simp only [ranks, List.map_map]
    apply List.map_congr_left
    intro picks hp
    exact cut_circleAttempts hj (hrows _ hp).1 (fun a ha => ((hrows _ hp).2 _ ha).1)
  have hrank : ∀ picks ∈ ranks, picks ≠ [] ∧ ∀ a ∈ picks, 0 < a ∧ a < m := by
    intro picks hp
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hp
    refine ⟨by simpa using (hrows _ hr).1, ?_⟩
    intro rank ha
    obtain ⟨a, hamem, rfl⟩ := List.mem_map.mp ha
    exact ⟨((hrows _ hr).2 _ hamem).2, Nat.mod_lt _ (by omega)⟩
  have hstreet : rows.map (fun picks => streetAttempts m (picks.map (cutCoordinate m vacancy))) =
      ranks.map (streetAttempts m) := by rw [List.map_map]; rfl
  rw [hrot, hstreet]
  change (ranks.map (circleAttempts m)).foldl parkingStep [] =
    (ranks.map (streetAttempts m)).foldl parkingStep []
  apply parkingFold_cut
  · have hrel : ∀ picks ∈ ranks, ∃ after,
        circleAttempts m picks = streetAttempts m picks ++ 0 :: after := by
      intro picks hp
      have h := (hrank _ hp).2 _ (parkingLast_mem (hrank _ hp).1)
      exact circleAttempts_split h.1 h.2
    have hbuild (ls : List (List ℕ)) (hl : ∀ picks ∈ ls, ∃ after,
        circleAttempts m picks = streetAttempts m picks ++ 0 :: after) :
        List.Forall₂ (fun c s => ∃ after, c = s ++ 0 :: after)
          (ls.map (circleAttempts m)) (ls.map (streetAttempts m)) := by
      induction ls with
      | nil => exact .nil
      | cons row rest ih =>
        exact .cons (hl _ (List.mem_cons_self ..))
          (ih (fun picks hp => hl _ (List.mem_cons_of_mem _ hp)))
    exact hbuild ranks hrel
  · rcases hgood with hc | hs
    · left
      change none ∉ parkingRun (ranks.map (circleAttempts m)) ∧
        some 0 ∉ parkingRun (ranks.map (circleAttempts m))
      rw [← hrot, parkingRun_map_cut hj hbounded]
      constructor
      · intro hm
        obtain ⟨spot, hmem, he⟩ := List.mem_map.mp hm
        cases spot with
        | none => exact hc.1 hmem
        | some a => simp at he
      · intro hm
        obtain ⟨spot, hmem, he⟩ := List.mem_map.mp hm
        cases spot with
        | none => simp at he
        | some a =>
          have ha : a < m := by
            rcases parkingFold_mem hmem with h | ⟨row, hrow, ha⟩
            · simp at h
            · exact hbounded _ hrow _ ha
          have he' := (cut_coordinate_zero_iff hj ha).mp (Option.some.inj he)
          exact hc.2 (he' ▸ hmem)
    · right
      change none ∉ parkingRun (ranks.map (streetAttempts m)) ∧
        some 0 ∉ parkingRun (ranks.map (streetAttempts m))
      refine ⟨hstreet ▸ hs, ?_⟩
      intro h
      rcases parkingFold_mem h with hnil | ⟨row, hrow, hz⟩
      · simp at hnil
      · obtain ⟨picks, hmem, rfl⟩ := List.mem_map.mp hrow
        have hp := hrank _ hmem
        exact Nat.lt_irrefl _ (streetAttempts_pos hp.1 (fun a ha => (hp.2 a ha).1) _ hz)
