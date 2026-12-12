import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n s d : ℕ), 1 ≤ n → 1 ≤ s → 1 ≤ d →
  ∀ j : Fin (n + 1),
  let m := n + 1
  let CircularRow := Fin s → Fin (n + 1)
  let LinearRow := Fin s → Fin n
  let CircularPreference := Fin n → CircularRow
  let LinearPreference := Fin n → LinearRow
  let distance : ℕ → ℕ → ℕ := fun fromSpot toSpot =>
    (toSpot + m - fromSpot) % m
  let circularChoices : CircularRow → List ℕ := fun row =>
    (List.ofFn row).map fun p => p.val
  let linearRank : Fin n → ℕ := fun p => p.val + 1
  let linearChoices : LinearRow → List ℕ := fun row =>
    (List.ofFn row).map linearRank
  let firstChoice : List ℕ → ℕ := fun picks => picks.head?.getD 0
  let lastChoice : List ℕ → ℕ := fun picks => picks.getLast?.getD 0
  let successive : List ℕ → List (ℕ × ℕ) := fun picks =>
    picks.zip picks.tail
  let circularAdmissible : CircularRow → Prop := fun row =>
    let gaps := (successive (circularChoices row)).map (fun pair =>
      distance pair.1 pair.2)
    (∀ g ∈ gaps, d ≤ g) ∧ gaps.sum + d ≤ m
  let linearAdmissible : LinearRow → Prop := fun row =>
    ∀ pair ∈ successive (linearChoices row), pair.1 + d ≤ pair.2
  let returnGap : LinearRow → Prop := fun row =>
    let picks := linearChoices row
    lastChoice picks + d ≤ firstChoice picks + m
  let run : List (List ℕ) → List (Option ℕ) := fun queues =>
    queues.foldl (fun trace attempts =>
      trace ++ [attempts.find? (fun p => !(trace.contains (some p)))]) []
  let circularRun : CircularPreference → List (Option ℕ) := fun prefs =>
    run (List.ofFn (fun i : Fin n =>
      let picks := circularChoices (prefs i)
      picks ++ (List.range m).map (fun offset => (lastChoice picks + offset) % m)))
  let linearRun : LinearPreference → List (Option ℕ) := fun prefs =>
    run (List.ofFn (fun i : Fin n =>
      let picks := linearChoices (prefs i)
      picks ++ (List.range (n + 1 - lastChoice picks)).map
        (fun offset => lastChoice picks + offset)))
  let conditioned : CircularPreference → Prop := fun prefs =>
    (∀ i, circularAdmissible (prefs i)) ∧
      none ∉ circularRun prefs ∧ some j.val ∉ circularRun prefs
  let tuplesAvoidCut : CircularPreference → Prop := fun prefs =>
    ∀ i : Fin n,
      let ranks := (circularChoices (prefs i)).map (distance j.val)
      (∀ r ∈ ranks, 0 < r) ∧
      (∀ pair ∈ successive ranks, pair.1 < pair.2)
  let sweepsAvoidCut : CircularPreference → Prop := fun prefs =>
    let landings := circularRun prefs
    ∀ i : Fin n,
      let picks := circularChoices (prefs i)
      (∀ p ∈ picks, some p ∈ landings.take i.val) →
      ∃ landing : ℕ,
        (landings[i.val]?).getD none = some landing ∧
        distance j.val (lastChoice picks) ≤ distance j.val landing
  let avoidsCut : CircularPreference → Prop := fun prefs =>
    conditioned prefs ∧ tuplesAvoidCut prefs ∧ sweepsAvoidCut prefs
  let parksOnStreet : LinearPreference → Prop := fun prefs =>
    (∀ i, linearAdmissible (prefs i)) ∧ none ∉ linearRun prefs
  let fitsCircle : LinearPreference → Prop := fun prefs =>
    ∀ i, returnGap (prefs i)
  let lift : LinearPreference → CircularPreference := fun prefs i t =>
    ⟨(j.val + linearRank (prefs i t)) % m, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  let landsAt : Equiv.Perm (Fin n) → Fin n → LinearRow → Prop :=
    fun perm i row =>
      let picks := linearChoices row
      let spot := linearRank (perm i)
      let occupied : ℕ → Prop := fun p =>
        ∃ k : Fin n, k.val < i.val ∧ p = linearRank (perm k)
      (spot ∈ picks ∧ ∀ p ∈ picks, p < spot → occupied p) ∨
      ((∀ p ∈ picks, occupied p) ∧ lastChoice picks ≤ spot ∧
        ∀ p : ℕ, lastChoice picks ≤ p → p < spot → occupied p)
  let permutationCount : (LinearRow → Prop) → ℕ := fun filter =>
    Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun perm =>
      Finset.prod (Finset.univ : Finset (Fin n)) (fun i =>
        Nat.card {row : LinearRow // linearAdmissible row ∧ filter row ∧
          landsAt perm i row}))
  let circleFormula : ℕ :=
    if s * d ≤ m then m ^ (n - 1) * (Nat.choose (m - s * d + s - 1) (s - 1)) ^ n
    else 0
  let circularCount := Nat.card {prefs : CircularPreference // conditioned prefs}
  let noncrossingCount := Nat.card {prefs : CircularPreference // avoidsCut prefs}
  let linearCount := Nat.card {prefs : LinearPreference // parksOnStreet prefs}
  let cutFormula := permutationCount returnGap
  let linearFormula := permutationCount (fun _ => True)
  (∀ prefs, avoidsCut prefs ↔ conditioned prefs ∧ tuplesAvoidCut prefs) ∧
  Function.Injective lift ∧
  (∀ prefs, avoidsCut prefs ↔
    ∃ street, parksOnStreet street ∧ fitsCircle street ∧ lift street = prefs) ∧
  (∀ street, parksOnStreet street → fitsCircle street →
    (circularRun (lift street)).map (fun spot => spot.map (distance j.val)) =
      linearRun street) ∧
  circularCount = circleFormula ∧
  noncrossingCount = cutFormula ∧
  linearCount = linearFormula ∧
  (circularCount : ℤ) - (noncrossingCount : ℤ) = (circleFormula : ℤ) - (cutFormula : ℤ) ∧
  (circularCount : ℤ) - (linearCount : ℤ) = (circleFormula : ℤ) - (linearFormula : ℤ) ∧
  (n = 3 → s = 2 → d = 1 →
    circularCount = 432 ∧ noncrossingCount = 24 ∧ linearCount = 24)
