import CutPreferences

theorem parkingFold_length (queues : List (List ℕ)) (trace : List (Option ℕ)) :
    (queues.foldl parkingStep trace).length = trace.length + queues.length := by
  induction queues generalizing trace with
  | nil => simp
  | cons attempts rest ih =>
    rw [List.foldl_cons, ih]
    simp only [parkingStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem parkingRun_length (queues : List (List ℕ)) :
    (parkingRun queues).length = queues.length := by
  simpa only [parkingRun, List.length_nil, Nat.zero_add] using parkingFold_length queues []

theorem parkingRun_split_at {queues : List (List ℕ)} {i : ℕ} (hi : i < queues.length) :
    ∃ tail, parkingRun queues = parkingStep (parkingRun (queues.take i)) queues[i] ++ tail := by
  have hq : queues = queues.take i ++ queues[i] :: queues.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hm : parkingRun queues =
      (queues.drop (i + 1)).foldl parkingStep (parkingStep (parkingRun (queues.take i)) queues[i]) := by
    calc
      _ = parkingRun (queues.take i ++ queues[i] :: queues.drop (i + 1)) :=
        congrArg parkingRun hq
      _ = _ := by rw [parkingRun, List.foldl_append, List.foldl_cons]; rfl
  rw [hm]
  obtain ⟨tail, ht⟩ := parkingFold_prefix (queues := queues.drop (i + 1))
    (trace := parkingStep (parkingRun (queues.take i)) queues[i])
  exact ⟨tail, ht.symm⟩

theorem parkingRun_choice_at {queues : List (List ℕ)} {i : ℕ} (hi : i < queues.length) :
    ((parkingRun queues)[i]?).getD none =
      parkingChoice ((parkingRun queues).take i) queues[i] := by
  obtain ⟨tail, h⟩ := parkingRun_split_at hi
  have hlen : (parkingRun (queues.take i)).length = i := by
    rw [parkingRun_length, List.length_take_of_le (Nat.le_of_lt hi)]
  have ht : (parkingRun queues).take i = parkingRun (queues.take i) := by
    rw [h]
    simp only [parkingStep, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [ht, h]
  simp only [parkingStep, List.append_assoc, List.singleton_append]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

theorem streetChoice_of_occupied {trace : List (Option ℕ)} {picks : List ℕ} {m : ℕ}
    (h : ∀ a ∈ picks, some a ∈ trace) {rank : ℕ}
    (he : parkingChoice trace (streetAttempts m picks) = some rank) :
    parkingLast picks ≤ rank := by
  have hp : parkingChoice trace picks = none := by
    simpa [parkingChoice, List.find?_eq_none] using h
  simp only [parkingChoice, streetAttempts, List.find?_append] at he
  change ((parkingChoice trace picks).or _ = some rank) at he
  rw [hp] at he
  obtain ⟨off, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
  exact Nat.le_add_right _ _

def circleSweepsAvoid {n s : ℕ} (j : Fin (n + 1))
    (prefs : Fin n → Fin s → Fin (n + 1)) : Prop :=
  let landings := circleRun prefs
  ∀ i : Fin n,
    let picks := circlePicks (prefs i)
    (∀ p ∈ picks, some p ∈ landings.take i.val) →
    ∃ landing : ℕ, (landings[i.val]?).getD none = some landing ∧
      cutCoordinate (n + 1) j.val (parkingLast picks) ≤ cutCoordinate (n + 1) j.val landing

theorem circle_sweeps_of_tuples {n s d : ℕ} (hs : 0 < s) (j : Fin (n + 1))
    {prefs : Fin n → Fin s → Fin (n + 1)}
    (hc : circleConditioned j d prefs) (hr : circleTuplesAvoid j prefs) :
    circleSweepsAvoid j prefs := by
  obtain ⟨street, hrow, _⟩ := cutParking_eq_lift j prefs hr
  have htr := circleRun_cut hs j (fun i => (hrow i).symm) (Or.inl hc.2)
  unfold circleSweepsAvoid
  dsimp only
  intro i hall
  have hil : i.val < (circleRun prefs).length := by
    simpa only [circleRun, parkingRun_length, List.length_ofFn] using i.isLt
  obtain ⟨landing, hl⟩ : ∃ landing, (circleRun prefs)[i.val] = some landing := by
    have hm : (circleRun prefs)[i.val] ∈ circleRun prefs := List.getElem_mem hil
    cases he : (circleRun prefs)[i.val] with
    | none => exact (hc.2.1 (he ▸ hm)).elim
    | some p => exact ⟨p, rfl⟩
  refine ⟨landing, by simp [List.getElem?_eq_getElem hil, hl], ?_⟩
  have hocc : ∀ p ∈ streetPicks (street i), some p ∈ (streetRun street).take i.val := by
    intro r h
    rw [← htr, ← List.map_take]
    rw [hrow] at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨some p, hall p hp, rfl⟩
  have hstep :
      parkingChoice ((streetRun street).take i.val) (streetAttempts (n + 1) (streetPicks (street i))) =
        some (cutCoordinate (n + 1) j.val landing) := by
    let queues := List.ofFn (fun k => streetAttempts (n + 1) (streetPicks (street k)))
    have hiq : i.val < queues.length := by simp [queues]
    have hq := parkingRun_choice_at hiq
    have he : queues[i.val] = streetAttempts (n + 1) (streetPicks (street i)) := by
      simp [queues, List.getElem_ofFn]
    rw [he] at hq
    change parkingChoice ((parkingRun queues).take i.val) _ = _
    rw [← hq]
    change ((streetRun street)[i.val]?).getD none = _
    rw [← htr, List.getElem?_map, List.getElem?_eq_getElem hil, hl]
    rfl
  have hlast : parkingLast (streetPicks (street i)) =
      cutCoordinate (n + 1) j.val (parkingLast (circlePicks (prefs i))) := by
    rw [hrow, parkingLast_map (circlePicks_nonempty hs _)]
  rw [← hlast]
  exact streetChoice_of_occupied hocc hstep
