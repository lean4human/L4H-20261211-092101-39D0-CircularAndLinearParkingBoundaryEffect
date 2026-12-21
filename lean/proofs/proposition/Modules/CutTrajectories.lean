import CutCoordinates

def parkingChoice (trace : List (Option ℕ)) (attempts : List ℕ) : Option ℕ :=
  attempts.find? (fun p => !(trace.contains (some p)))

def parkingStep (trace : List (Option ℕ)) (attempts : List ℕ) : List (Option ℕ) :=
  trace ++ [parkingChoice trace attempts]

def parkingRun (queues : List (List ℕ)) : List (Option ℕ) :=
  queues.foldl parkingStep []

theorem parkingChoice_mem {trace : List (Option ℕ)} {attempts : List ℕ} {a : ℕ}
    (h : parkingChoice trace attempts = some a) : a ∈ attempts :=
  List.mem_of_find?_eq_some h

theorem parkingChoice_map {f : ℕ → ℕ} {valid : ℕ → Prop}
    (hinj : ∀ a b, valid a → valid b → f a = f b → a = b)
    {trace : List (Option ℕ)} {attempts : List ℕ}
    (ht : ∀ a, some a ∈ trace → valid a) (ha : ∀ a ∈ attempts, valid a) :
    parkingChoice (trace.map (Option.map f)) (attempts.map f) =
      (parkingChoice trace attempts).map f := by
  unfold parkingChoice
  rw [List.find?_map]
  congr 1
  apply List.find?_congr
  intro a hmem
  have hmapped : some (f a) ∈ trace.map (Option.map f) ↔ some a ∈ trace := by
    constructor
    · rintro h
      obtain ⟨spot, hm, he⟩ := List.mem_map.mp h
      cases spot with
      | none => simp at he
      | some b =>
        have hab : b = a := hinj _ _ (ht _ hm) (ha _ hmem) (Option.some.inj he)
        simpa [hab] using hm
    · intro h
      exact List.mem_map.mpr ⟨some a, h, rfl⟩
  simp only [Function.comp_apply, List.contains_eq_mem, hmapped]

theorem parkingFold_map {f : ℕ → ℕ} {valid : ℕ → Prop}
    (hinj : ∀ a b, valid a → valid b → f a = f b → a = b)
    {queues : List (List ℕ)} {trace : List (Option ℕ)}
    (ht : ∀ a, some a ∈ trace → valid a)
    (hq : ∀ attempts ∈ queues, ∀ a ∈ attempts, valid a) :
    (queues.map (List.map f)).foldl parkingStep (trace.map (Option.map f)) =
      (queues.foldl parkingStep trace).map (Option.map f) := by
  induction queues generalizing trace with
  | nil => rfl
  | cons attempts rest ih =>
    have ha := hq attempts (List.mem_cons_self ..)
    have hstep : parkingStep (trace.map (Option.map f)) (attempts.map f) =
        (parkingStep trace attempts).map (Option.map f) := by
      simp only [parkingStep, List.map_append, List.map_cons, List.map_nil]
      rw [parkingChoice_map hinj ht ha]
    have ht' : ∀ a, some a ∈ parkingStep trace attempts → valid a := by
      intro a hm
      simp only [parkingStep, List.mem_append, List.mem_singleton] at hm
      exact hm.elim (ht a) (fun he => ha a (parkingChoice_mem he.symm))
    simp only [List.map_cons, List.foldl_cons, hstep]
    exact ih ht' (fun row hr => hq row (List.mem_cons_of_mem _ hr))

theorem parkingRun_map_cut {m vacancy : ℕ} (hj : vacancy < m)
    {queues : List (List ℕ)} (hq : ∀ attempts ∈ queues, ∀ a ∈ attempts, a < m) :
    parkingRun (queues.map (List.map (cutCoordinate m vacancy))) =
      (parkingRun queues).map (Option.map (cutCoordinate m vacancy)) := by
  refine parkingFold_map (valid := fun a => a < m) (trace := []) ?_ ?_ hq
  · intro a b ha hb hab
    simpa only [lift_cut_coordinate hj ha, lift_cut_coordinate hj hb] using
      congrArg (liftCoordinate m vacancy) hab
  · simp

theorem parkingFold_prefix {queues : List (List ℕ)} {trace : List (Option ℕ)} :
    trace <+: queues.foldl parkingStep trace := by
  induction queues generalizing trace with
  | nil => exact List.prefix_rfl
  | cons attempts rest ih =>
    exact (List.prefix_append trace [parkingChoice trace attempts]).trans ih

theorem parkingChoice_append_boundary {trace : List (Option ℕ)} {street after : List ℕ}
    (hfree : some 0 ∉ trace) :
    parkingChoice trace (street ++ 0 :: after) =
      (parkingChoice trace street).or (some 0) := by
  simp [parkingChoice, hfree]

theorem parkingFold_cut {circle street : List (List ℕ)} {trace : List (Option ℕ)}
    (hq : List.Forall₂ (fun c s => ∃ after, c = s ++ 0 :: after) circle street)
    (hgood :
      (none ∉ circle.foldl parkingStep trace ∧ some 0 ∉ circle.foldl parkingStep trace) ∨
      (none ∉ street.foldl parkingStep trace ∧ some 0 ∉ street.foldl parkingStep trace)) :
    circle.foldl parkingStep trace = street.foldl parkingStep trace := by
  induction hq generalizing trace with
  | nil => rfl
  | @cons c s cs ss hs _ ih =>
    obtain ⟨after, rfl⟩ := hs
    simp only [List.foldl_cons] at hgood ⊢
    have hfree : some 0 ∉ trace := by
      intro hm
      rcases hgood with h | h
      · exact h.2 (parkingFold_prefix.subset (parkingFold_prefix (queues := [_]).subset hm))
      · exact h.2 (parkingFold_prefix.subset (parkingFold_prefix (queues := [_]).subset hm))
    have hs : parkingChoice trace s ≠ none := by
      intro hn
      rcases hgood with h | h
      · apply h.2
        apply parkingFold_prefix.subset
        simp [parkingStep, parkingChoice_append_boundary hfree, hn]
      · apply h.1
        apply parkingFold_prefix.subset
        simp [parkingStep, hn]
    have he : parkingStep trace (s ++ 0 :: after) = parkingStep trace s := by
      simp only [parkingStep, parkingChoice_append_boundary hfree]
      cases h : parkingChoice trace s with
      | none => exact (hs h).elim
      | some rank => rfl
    rw [he] at hgood ⊢
    exact ih hgood
