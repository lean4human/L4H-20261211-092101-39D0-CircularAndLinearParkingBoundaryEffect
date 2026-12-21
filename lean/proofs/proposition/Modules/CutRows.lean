import CutQueues

def parkingAdjacent (picks : List ℕ) : List (ℕ × ℕ) := picks.zip picks.tail

def parkingFirst (picks : List ℕ) : ℕ := picks.head?.getD 0

def parkingGaps (m : ℕ) (picks : List ℕ) : List ℕ :=
  (parkingAdjacent picks).map (fun p => cutCoordinate m p.1 p.2)

def circleAdmissible (m d : ℕ) (picks : List ℕ) : Prop :=
  (∀ g ∈ parkingGaps m picks, d ≤ g) ∧ (parkingGaps m picks).sum + d ≤ m

def streetAdmissible (d : ℕ) (picks : List ℕ) : Prop :=
  ∀ p ∈ parkingAdjacent picks, p.1 + d ≤ p.2

def streetReturnGap (m d : ℕ) (picks : List ℕ) : Prop :=
  parkingLast picks + d ≤ parkingFirst picks + m

theorem parkingAdjacent_map (f : ℕ → ℕ) (picks : List ℕ) :
    parkingAdjacent (picks.map f) = (parkingAdjacent picks).map (Prod.map f f) := by
  rw [parkingAdjacent, parkingAdjacent, ← List.map_tail, List.zip_map]

theorem parkingAdjacent_mem {picks : List ℕ} {pair : ℕ × ℕ}
    (hp : pair ∈ parkingAdjacent picks) : pair.1 ∈ picks ∧ pair.2 ∈ picks := by
  obtain ⟨a, b⟩ := pair
  exact ⟨List.of_mem_zip hp |>.1, List.mem_of_mem_tail (List.of_mem_zip hp |>.2)⟩

theorem parking_span {picks : List ℕ}
    (hs : ∀ p ∈ parkingAdjacent picks, p.1 ≤ p.2) :
    ((parkingAdjacent picks).map (fun p => p.2 - p.1)).sum + parkingFirst picks =
      parkingLast picks := by
  induction picks with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [parkingAdjacent, parkingFirst, parkingLast]
    | cons b rest =>
      have hab : a ≤ b := hs (a, b) (List.mem_cons_self ..)
      have ht : ∀ p ∈ parkingAdjacent (b :: rest), p.1 ≤ p.2 :=
        fun p h => hs p (List.mem_cons_of_mem _ h)
      have h := ih ht
      change _ + b = _ at h
      have hlast : parkingLast (a :: b :: rest) = parkingLast (b :: rest) := by
        simp [parkingLast]
      rw [hlast]
      change (b - a + ((parkingAdjacent (b :: rest)).map (fun p => p.2 - p.1)).sum) + a = _
      omega

theorem circle_admissible_cut_iff {m vacancy d : ℕ} (hj : vacancy < m)
    {picks : List ℕ} (hp : ∀ a ∈ picks, a < m)
    (hs : ∀ p ∈ parkingAdjacent (picks.map (cutCoordinate m vacancy)), p.1 ≤ p.2) :
    circleAdmissible m d picks ↔
      streetAdmissible d (picks.map (cutCoordinate m vacancy)) ∧
      streetReturnGap m d (picks.map (cutCoordinate m vacancy)) := by
  let rank := cutCoordinate m vacancy
  have hdist (p : ℕ × ℕ) (hm : p ∈ parkingAdjacent picks) :
      cutCoordinate m p.1 p.2 = rank p.2 - rank p.1 := by
    have hmem := parkingAdjacent_mem hm
    apply cut_coordinate_distance_of_ordered_rank hj (hp _ hmem.1) (hp _ hmem.2)
    apply hs (rank p.1, rank p.2)
    rw [parkingAdjacent_map]
    exact List.mem_map.mpr ⟨p, hm, rfl⟩
  have hgaps : parkingGaps m picks =
      (parkingAdjacent (picks.map rank)).map (fun p => p.2 - p.1) := by
    rw [parkingGaps, parkingAdjacent_map, List.map_map]
    apply List.map_congr_left
    intro pair hm
    exact hdist pair hm
  rw [circleAdmissible, hgaps]
  have hspan := parking_span hs
  dsimp only [rank]
  unfold streetAdmissible streetReturnGap
  simp only [List.forall_mem_map]
  constructor
  · intro h
    exact ⟨fun p hm => by have := h.1 p hm; have := hs p hm; omega, by omega⟩
  · intro h
    exact ⟨fun p hm => by have := h.1 p hm; omega, by omega⟩

theorem streetAdmissible_ordered {d : ℕ} {picks : List ℕ} (hd : 0 < d)
    (hp : streetAdmissible d picks) :
    ∀ p ∈ parkingAdjacent picks, p.1 < p.2 := by
  intro p hm
  have := hp p hm
  omega
