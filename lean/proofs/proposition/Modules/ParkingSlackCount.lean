import ParkingGapLists

def boundedSlacks (k budget : ℕ) :=
  {f : Fin k → ℕ // (∑ i, f i) ≤ budget}

def exactSlacks (k budget : ℕ) :=
  {f : Fin k → ℕ // (∑ i, f i) = budget}

def parkingSlackExtend (k budget : ℕ) (f : boundedSlacks k budget) :
    exactSlacks (k + 1) budget :=
  ⟨Fin.cons (budget - ∑ i, f.val i) f.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h := f.2
    omega⟩

theorem parkingSlackExtend_bijective (k budget : ℕ) :
    Function.Bijective (parkingSlackExtend k budget) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext i
    simpa only [parkingSlackExtend, Fin.cons_succ] using
      congrFun (congrArg Subtype.val he) i.succ
  · intro g
    let f : Fin k → ℕ := fun i => g.val i.succ
    have hg : g.val 0 + (∑ i, f i) = budget := (Fin.sum_univ_succ g.val).symm.trans g.2
    refine ⟨⟨f, by omega⟩, ?_⟩
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [parkingSlackExtend, Fin.cons_zero]
      omega
    · simp only [parkingSlackExtend, Fin.cons_succ, f]

theorem boundedSlacks_card (k budget : ℕ) :
    Nat.card (boundedSlacks k budget) = (budget + k).choose k := by
  classical
  let e := (Finsupp.equivFunOnFinite (α := Fin (k + 1)) (M := ℕ)).symm
  have he (f : Fin (k + 1) → ℕ) :
      (∑ i, f i) = budget ↔
        e f ∈ (Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag budget := by
    rw [Finset.mem_finsuppAntidiag]
    simp [e]
  calc
    Nat.card (boundedSlacks k budget) = Nat.card (exactSlacks (k + 1) budget) :=
      Nat.card_congr (Equiv.ofBijective _ (parkingSlackExtend_bijective k budget))
    _ = Nat.card ↥((Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag budget) :=
      Nat.card_congr (e.subtypeEquiv he)
    _ = (budget + k).choose k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [show k + 1 + budget - 1 = budget + k by omega, Nat.choose_symm_add]

theorem parking_sum_ofFn {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

def parkingListEntries {len : ℕ} (xs : List ℕ) (h : xs.length = len) (i : Fin len) : ℕ :=
  xs[i.val]'(by rw [h]; exact i.isLt)

theorem parking_list_of_entries {len : ℕ} (xs : List ℕ) (h : xs.length = len) :
    List.ofFn (parkingListEntries xs h) = xs := by
  subst len
  exact List.ofFn_getElem

theorem parking_entries_of_list {len : ℕ} (f : Fin len → ℕ) (i : Fin len) :
    parkingListEntries (List.ofFn f) List.length_ofFn i = f i := by
  exact List.getElem_ofFn _
