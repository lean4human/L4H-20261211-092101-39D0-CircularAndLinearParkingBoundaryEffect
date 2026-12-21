import Mathlib

def cutCoordinate (m vacancy spot : ℕ) : ℕ := (spot + m - vacancy) % m

def liftCoordinate (m vacancy rank : ℕ) : ℕ := (vacancy + rank) % m

theorem cut_lift_coordinate {m vacancy rank : ℕ} (hj : vacancy < m) (hr : rank < m) :
    cutCoordinate m vacancy (liftCoordinate m vacancy rank) = rank := by
  unfold cutCoordinate liftCoordinate
  by_cases h : vacancy+rank < m
  · rw [Nat.mod_eq_of_lt h, show vacancy+rank+m-vacancy = rank+m by omega]
    simp [Nat.mod_eq_of_lt hr]
  · have he : m ≤ vacancy+rank := le_of_not_gt h
    have hlt : vacancy+rank-m < m := by omega
    rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt hlt]
    rw [show vacancy+rank-m+m-vacancy = rank by omega, Nat.mod_eq_of_lt hr]

theorem lift_cut_coordinate {m vacancy spot : ℕ} (hj : vacancy < m) (hp : spot < m) :
    liftCoordinate m vacancy (cutCoordinate m vacancy spot) = spot := by
  unfold cutCoordinate liftCoordinate
  by_cases h : vacancy ≤ spot
  · have hs : m ≤ spot + m - vacancy := by omega
    rw [Nat.mod_eq_sub_mod hs, show spot+m-vacancy-m = spot-vacancy by omega]
    rw [Nat.mod_eq_of_lt (show spot-vacancy < m by omega)]
    rw [show vacancy+(spot-vacancy)=spot by omega, Nat.mod_eq_of_lt hp]
  · rw [Nat.mod_eq_of_lt (show spot+m-vacancy < m by omega)]
    rw [show vacancy+(spot+m-vacancy)=spot+m by omega]
    simp [Nat.mod_eq_of_lt hp]

theorem cut_coordinate_zero_iff {m vacancy spot : ℕ} (hj : vacancy < m) (hp : spot < m) :
    cutCoordinate m vacancy spot = 0 ↔ spot = vacancy := by
  constructor
  · intro h
    have he := lift_cut_coordinate hj hp
    rw [h, liftCoordinate, Nat.add_zero, Nat.mod_eq_of_lt hj] at he
    exact he.symm
  · intro he
    subst spot
    unfold cutCoordinate
    rw [show vacancy+m-vacancy=m by omega, Nat.mod_self]

theorem cut_coordinate_of_le {m vacancy spot : ℕ} (_hj : vacancy < m)
    (hp : spot < m) (h : vacancy ≤ spot) :
    cutCoordinate m vacancy spot = spot - vacancy := by
  unfold cutCoordinate
  rw [Nat.mod_eq_sub_mod (show m ≤ spot + m - vacancy by omega),
    show spot + m - vacancy - m = spot - vacancy by omega,
    Nat.mod_eq_of_lt (show spot - vacancy < m by omega)]

theorem cut_coordinate_of_lt {m vacancy spot : ℕ} (hj : vacancy < m)
    (h : spot < vacancy) :
    cutCoordinate m vacancy spot = spot + m - vacancy := by
  unfold cutCoordinate
  exact Nat.mod_eq_of_lt (by omega)

theorem cut_coordinate_distance_of_ordered_rank {m vacancy a b : ℕ}
    (hj : vacancy < m) (ha : a < m) (hb : b < m)
    (horder : cutCoordinate m vacancy a ≤ cutCoordinate m vacancy b) :
    cutCoordinate m a b = cutCoordinate m vacancy b - cutCoordinate m vacancy a := by
  by_cases ha' : vacancy ≤ a <;> by_cases hb' : vacancy ≤ b
  · rw [cut_coordinate_of_le hj ha ha', cut_coordinate_of_le hj hb hb'] at horder ⊢
    rw [cut_coordinate_of_le ha hb (by omega)]
    omega
  · rw [cut_coordinate_of_le hj ha ha', cut_coordinate_of_lt hj (by omega : b < vacancy)]
    rw [cut_coordinate_of_lt ha (by omega : b < a)]
    omega
  · rw [cut_coordinate_of_lt hj (by omega : a < vacancy), cut_coordinate_of_le hj hb hb']
      at horder
    omega
  · rw [cut_coordinate_of_lt hj (by omega : a < vacancy),
      cut_coordinate_of_lt hj (by omega : b < vacancy)] at horder ⊢
    rw [cut_coordinate_of_le ha hb (by omega)]
    omega

theorem lift_preferences_injective {n s : ℕ} (j : Fin (n+1)) :
    Function.Injective
      (fun (prefs : Fin n → Fin s → Fin n) i k =>
        (⟨liftCoordinate (n+1) j.val ((prefs i k).val+1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩ :
          Fin (n+1))) := by
  intro left right h
  funext i k
  have hcoord := congrArg (fun f : Fin n → Fin s → Fin (n+1) =>
    cutCoordinate (n+1) j.val (f i k).val) h
  dsimp only at hcoord
  rw [cut_lift_coordinate j.isLt (Nat.succ_lt_succ (left i k).isLt),
    cut_lift_coordinate j.isLt (Nat.succ_lt_succ (right i k).isLt)] at hcoord
  exact Fin.ext (Nat.succ.inj hcoord)

theorem cut_coordinate_advance {m vacancy a offset : ℕ} (hj : vacancy < m) (ha : a < m) :
    cutCoordinate m vacancy ((a + offset) % m) =
      (cutCoordinate m vacancy a + offset) % m := by
  have hl : liftCoordinate m vacancy ((cutCoordinate m vacancy a + offset) % m) =
      (a + offset) % m := by
    calc
      _ = (liftCoordinate m vacancy (cutCoordinate m vacancy a) + offset) % m := by
        simp only [liftCoordinate, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      _ = _ := by rw [lift_cut_coordinate hj ha]
  rw [← hl, cut_lift_coordinate hj (Nat.mod_lt _ (by omega))]
