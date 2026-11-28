import OMAStatements.S_oeis_a159227

-- Credit: @pmaster
-- Count allowed square arrays via their successive vertical pair sums.

namespace Square27

abbrev Sym := Fin 6
abbrev Mask := Finset Sym
abbrev State := Mask × Mask
abbrev Grid (h w : ℕ) := Fin (h+1) → Fin (w+2) → Sym

def weight (x : Sym) : ℕ := x.val ^ 2

def step (s : ℕ) (u : Mask) : Mask :=
  Finset.univ.filter (fun x => ∃ y ∈ u, weight x + weight y = s)

def next (u : State) (s : Fin 28) : State := (step s.val u.1,step (27-s.val) u.2)

def atColumn (u : State) (j : ℕ) : Mask := if j % 2 = 0 then u.1 else u.2

def Valid {h w : ℕ} (u : State) (x : Grid h w) : Prop :=
  (∀ j, x 0 j ∈ atColumn u j.val) ∧
    ∀ (i : Fin h) (j : Fin (w+1)), weight (x i.castSucc j.castSucc) +
      weight (x i.castSucc j.succ) + weight (x i.succ j.castSucc) +
      weight (x i.succ j.succ) = 27

instance {h w : ℕ} (u : State) (x : Grid h w) : Decidable (Valid u x) := by
  unfold Valid
  infer_instance

def ways (h w : ℕ) (u : State) : ℕ := Fintype.card {x : Grid h w // Valid u x}

def start : State := (Finset.univ,Finset.univ)

end Square27

namespace Square27

abbrev Idx := Fin 25
abbrev Group := Fin 6

def maskState : Idx → State := ![({0},{1}), ({0},{3}), ({0},{5}), ({0,1},{1,5}), ({0,3},{3}), ({0,3,4,5},{1}), ({1},{0}), ({1},{0,3,4,5}), ({1},{1}), ({1},{3}), ({1},{4}), ({1},{5}), ({1,3},{1,4}), ({1,4},{1,3}), ({1,5},{0,1}), ({3},{0}), ({3},{0,3}), ({3},{1}), ({3},{3}), ({3},{4}), ({4},{1}), ({4},{3}), ({5},{0}), ({5},{1}), ({0,1,2,3,4,5},{0,1,2,3,4,5})]

def edges : Idx → List Idx := ![[11, 23], [18], [8], [3, 6, 19, 21, 23, 22], [4, 15], [11, 10, 9, 5, 6], [11, 23], [0, 7, 17, 20, 23], [2, 19, 21, 22], [10, 20], [9, 17], [0, 6], [2, 9, 12, 21, 20, 22], [2, 10, 19, 13, 17, 22], [2, 11, 19, 21, 0, 14], [18], [1, 16], [10, 20], [1, 15], [8], [9, 17], [8], [8], [0, 6], [3, 7, 4, 12, 13, 16, 5, 14]]

def groupSizes : Group → ℕ × ℕ := ![(1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (4, 1)]

def groupOf : Idx → Group := ![0, 0, 0, 4, 3, 5, 0, 2, 0, 0, 0, 0, 4, 4, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

def coeffAt0 : Idx → Group → ℕ := ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

def coeffAt1 : Idx → Group → ℕ := ![![2, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![5, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0], ![4, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 0, 0], ![4, 0, 1, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![5, 0, 0, 0, 1, 0], ![5, 0, 0, 0, 1, 0], ![5, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 4, 1]]

def coeffAt2 : Idx → Group → ℕ := ![![4, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![12, 0, 0, 0, 1, 0], ![2, 0, 0, 1, 0, 0], ![12, 0, 0, 0, 0, 1], ![4, 0, 0, 0, 0, 0], ![12, 0, 1, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![12, 0, 0, 0, 1, 0], ![12, 0, 0, 0, 1, 0], ![12, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![30, 1, 1, 1, 4, 1]]

def coeffAt3 : Idx → Group → ℕ := ![![8, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 1, 0], ![4, 0, 0, 1, 0, 0], ![28, 0, 0, 0, 0, 1], ![8, 0, 0, 0, 0, 0], ![28, 0, 1, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 1, 0], ![32, 0, 0, 0, 1, 0], ![32, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 0, 0], ![4, 1, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![76, 1, 1, 1, 4, 1]]

def coeffAt4 : Idx → Group → ℕ := ![![16, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![60, 0, 0, 0, 1, 0], ![6, 0, 0, 1, 0, 0], ![60, 0, 0, 0, 0, 1], ![16, 0, 0, 0, 0, 0], ![60, 0, 1, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![60, 0, 0, 0, 1, 0], ![60, 0, 0, 0, 1, 0], ![60, 0, 0, 0, 1, 0], ![4, 0, 0, 0, 0, 0], ![6, 1, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![192, 1, 1, 1, 4, 1]]

def coeffAt5 : Idx → Group → ℕ := ![![32, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![140, 0, 0, 0, 1, 0], ![10, 0, 0, 1, 0, 0], ![124, 0, 0, 0, 0, 1], ![32, 0, 0, 0, 0, 0], ![124, 0, 1, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![140, 0, 0, 0, 1, 0], ![140, 0, 0, 0, 1, 0], ![140, 0, 0, 0, 1, 0], ![4, 0, 0, 0, 0, 0], ![10, 1, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0], ![32, 0, 0, 0, 0, 0], ![372, 1, 1, 1, 4, 1]]

def coeffAt6 : Idx → Group → ℕ := ![![64, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![252, 0, 0, 0, 1, 0], ![14, 0, 0, 1, 0, 0], ![252, 0, 0, 0, 0, 1], ![64, 0, 0, 0, 0, 0], ![252, 0, 1, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![252, 0, 0, 0, 1, 0], ![252, 0, 0, 0, 1, 0], ![252, 0, 0, 0, 1, 0], ![8, 0, 0, 0, 0, 0], ![14, 1, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![64, 0, 0, 0, 0, 0], ![828, 1, 1, 1, 4, 1]]

def coeff (h : ℕ) (i : Idx) (g : Group) : ℕ := match h with
  | 0 => coeffAt0 i g
  | 1 => coeffAt1 i g
  | 2 => coeffAt2 i g
  | 3 => coeffAt3 i g
  | 4 => coeffAt4 i g
  | 5 => coeffAt5 i g
  | 6 => coeffAt6 i g
  | _ => 0

end Square27

namespace Square27

def live (u : State) : Bool := !(u.1 = ∅ || u.2 = ∅)

def tr (i : Idx) (f : Idx → ℕ) : ℕ := ((edges i).map f).sum

def qWeight (g : Group) := (groupSizes g).1 * (groupSizes g).2

theorem mask_start : maskState 24 = start := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_0  : ((List.ofFn (next (maskState (0 : Idx)))).filter live) = (edges (0 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_1  : ((List.ofFn (next (maskState (1 : Idx)))).filter live) = (edges (1 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_2  : ((List.ofFn (next (maskState (2 : Idx)))).filter live) = (edges (2 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_3  : ((List.ofFn (next (maskState (3 : Idx)))).filter live) = (edges (3 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_4  : ((List.ofFn (next (maskState (4 : Idx)))).filter live) = (edges (4 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_5  : ((List.ofFn (next (maskState (5 : Idx)))).filter live) = (edges (5 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_6  : ((List.ofFn (next (maskState (6 : Idx)))).filter live) = (edges (6 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_7  : ((List.ofFn (next (maskState (7 : Idx)))).filter live) = (edges (7 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_8  : ((List.ofFn (next (maskState (8 : Idx)))).filter live) = (edges (8 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_9  : ((List.ofFn (next (maskState (9 : Idx)))).filter live) = (edges (9 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_10  : ((List.ofFn (next (maskState (10 : Idx)))).filter live) = (edges (10 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_11  : ((List.ofFn (next (maskState (11 : Idx)))).filter live) = (edges (11 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_12  : ((List.ofFn (next (maskState (12 : Idx)))).filter live) = (edges (12 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_13  : ((List.ofFn (next (maskState (13 : Idx)))).filter live) = (edges (13 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_14  : ((List.ofFn (next (maskState (14 : Idx)))).filter live) = (edges (14 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_15  : ((List.ofFn (next (maskState (15 : Idx)))).filter live) = (edges (15 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_16  : ((List.ofFn (next (maskState (16 : Idx)))).filter live) = (edges (16 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_17  : ((List.ofFn (next (maskState (17 : Idx)))).filter live) = (edges (17 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_18  : ((List.ofFn (next (maskState (18 : Idx)))).filter live) = (edges (18 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_19  : ((List.ofFn (next (maskState (19 : Idx)))).filter live) = (edges (19 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_20  : ((List.ofFn (next (maskState (20 : Idx)))).filter live) = (edges (20 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_21  : ((List.ofFn (next (maskState (21 : Idx)))).filter live) = (edges (21 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_22  : ((List.ofFn (next (maskState (22 : Idx)))).filter live) = (edges (22 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_23  : ((List.ofFn (next (maskState (23 : Idx)))).filter live) = (edges (23 : Idx)).map maskState := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem valid_edges_24  : ((List.ofFn (next (maskState (24 : Idx)))).filter live) = (edges (24 : Idx)).map maskState := by
  decide +kernel

theorem valid_edges (i : Idx) : ((List.ofFn (next (maskState i))).filter live) = (edges i).map maskState := by
  fin_cases i
  · exact valid_edges_0
  · exact valid_edges_1
  · exact valid_edges_2
  · exact valid_edges_3
  · exact valid_edges_4
  · exact valid_edges_5
  · exact valid_edges_6
  · exact valid_edges_7
  · exact valid_edges_8
  · exact valid_edges_9
  · exact valid_edges_10
  · exact valid_edges_11
  · exact valid_edges_12
  · exact valid_edges_13
  · exact valid_edges_14
  · exact valid_edges_15
  · exact valid_edges_16
  · exact valid_edges_17
  · exact valid_edges_18
  · exact valid_edges_19
  · exact valid_edges_20
  · exact valid_edges_21
  · exact valid_edges_22
  · exact valid_edges_23
  · exact valid_edges_24

set_option maxHeartbeats 4000000 in
private theorem edges_interior_0  : ∀ j ∈ edges (0 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_1  : ∀ j ∈ edges (1 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_2  : ∀ j ∈ edges (2 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_3  : ∀ j ∈ edges (3 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_4  : ∀ j ∈ edges (4 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_5  : ∀ j ∈ edges (5 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_6  : ∀ j ∈ edges (6 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_7  : ∀ j ∈ edges (7 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_8  : ∀ j ∈ edges (8 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_9  : ∀ j ∈ edges (9 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_10  : ∀ j ∈ edges (10 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_11  : ∀ j ∈ edges (11 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_12  : ∀ j ∈ edges (12 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_13  : ∀ j ∈ edges (13 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_14  : ∀ j ∈ edges (14 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_15  : ∀ j ∈ edges (15 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_16  : ∀ j ∈ edges (16 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_17  : ∀ j ∈ edges (17 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_18  : ∀ j ∈ edges (18 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_19  : ∀ j ∈ edges (19 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_20  : ∀ j ∈ edges (20 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_21  : ∀ j ∈ edges (21 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_22  : ∀ j ∈ edges (22 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_23  : ∀ j ∈ edges (23 : Idx), j.val < 24 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem edges_interior_24  : ∀ j ∈ edges (24 : Idx), j.val < 24 := by
  decide +kernel

theorem edges_interior (i : Idx) : ∀ j ∈ edges i, j.val < 24 := by
  fin_cases i
  · exact edges_interior_0
  · exact edges_interior_1
  · exact edges_interior_2
  · exact edges_interior_3
  · exact edges_interior_4
  · exact edges_interior_5
  · exact edges_interior_6
  · exact edges_interior_7
  · exact edges_interior_8
  · exact edges_interior_9
  · exact edges_interior_10
  · exact edges_interior_11
  · exact edges_interior_12
  · exact edges_interior_13
  · exact edges_interior_14
  · exact edges_interior_15
  · exact edges_interior_16
  · exact edges_interior_17
  · exact edges_interior_18
  · exact edges_interior_19
  · exact edges_interior_20
  · exact edges_interior_21
  · exact edges_interior_22
  · exact edges_interior_23
  · exact edges_interior_24

set_option maxHeartbeats 4000000 in
private theorem class_correct_0  : (0 : Idx).val < 24 → ((maskState (0 : Idx)).1.card,(maskState (0 : Idx)).2.card) = groupSizes (groupOf (0 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_1  : (1 : Idx).val < 24 → ((maskState (1 : Idx)).1.card,(maskState (1 : Idx)).2.card) = groupSizes (groupOf (1 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_2  : (2 : Idx).val < 24 → ((maskState (2 : Idx)).1.card,(maskState (2 : Idx)).2.card) = groupSizes (groupOf (2 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_3  : (3 : Idx).val < 24 → ((maskState (3 : Idx)).1.card,(maskState (3 : Idx)).2.card) = groupSizes (groupOf (3 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_4  : (4 : Idx).val < 24 → ((maskState (4 : Idx)).1.card,(maskState (4 : Idx)).2.card) = groupSizes (groupOf (4 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_5  : (5 : Idx).val < 24 → ((maskState (5 : Idx)).1.card,(maskState (5 : Idx)).2.card) = groupSizes (groupOf (5 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_6  : (6 : Idx).val < 24 → ((maskState (6 : Idx)).1.card,(maskState (6 : Idx)).2.card) = groupSizes (groupOf (6 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_7  : (7 : Idx).val < 24 → ((maskState (7 : Idx)).1.card,(maskState (7 : Idx)).2.card) = groupSizes (groupOf (7 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_8  : (8 : Idx).val < 24 → ((maskState (8 : Idx)).1.card,(maskState (8 : Idx)).2.card) = groupSizes (groupOf (8 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_9  : (9 : Idx).val < 24 → ((maskState (9 : Idx)).1.card,(maskState (9 : Idx)).2.card) = groupSizes (groupOf (9 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_10  : (10 : Idx).val < 24 → ((maskState (10 : Idx)).1.card,(maskState (10 : Idx)).2.card) = groupSizes (groupOf (10 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_11  : (11 : Idx).val < 24 → ((maskState (11 : Idx)).1.card,(maskState (11 : Idx)).2.card) = groupSizes (groupOf (11 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_12  : (12 : Idx).val < 24 → ((maskState (12 : Idx)).1.card,(maskState (12 : Idx)).2.card) = groupSizes (groupOf (12 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_13  : (13 : Idx).val < 24 → ((maskState (13 : Idx)).1.card,(maskState (13 : Idx)).2.card) = groupSizes (groupOf (13 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_14  : (14 : Idx).val < 24 → ((maskState (14 : Idx)).1.card,(maskState (14 : Idx)).2.card) = groupSizes (groupOf (14 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_15  : (15 : Idx).val < 24 → ((maskState (15 : Idx)).1.card,(maskState (15 : Idx)).2.card) = groupSizes (groupOf (15 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_16  : (16 : Idx).val < 24 → ((maskState (16 : Idx)).1.card,(maskState (16 : Idx)).2.card) = groupSizes (groupOf (16 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_17  : (17 : Idx).val < 24 → ((maskState (17 : Idx)).1.card,(maskState (17 : Idx)).2.card) = groupSizes (groupOf (17 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_18  : (18 : Idx).val < 24 → ((maskState (18 : Idx)).1.card,(maskState (18 : Idx)).2.card) = groupSizes (groupOf (18 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_19  : (19 : Idx).val < 24 → ((maskState (19 : Idx)).1.card,(maskState (19 : Idx)).2.card) = groupSizes (groupOf (19 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_20  : (20 : Idx).val < 24 → ((maskState (20 : Idx)).1.card,(maskState (20 : Idx)).2.card) = groupSizes (groupOf (20 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_21  : (21 : Idx).val < 24 → ((maskState (21 : Idx)).1.card,(maskState (21 : Idx)).2.card) = groupSizes (groupOf (21 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_22  : (22 : Idx).val < 24 → ((maskState (22 : Idx)).1.card,(maskState (22 : Idx)).2.card) = groupSizes (groupOf (22 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_23  : (23 : Idx).val < 24 → ((maskState (23 : Idx)).1.card,(maskState (23 : Idx)).2.card) = groupSizes (groupOf (23 : Idx)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem class_correct_24  : (24 : Idx).val < 24 → ((maskState (24 : Idx)).1.card,(maskState (24 : Idx)).2.card) = groupSizes (groupOf (24 : Idx)) := by
  decide +kernel

theorem class_correct (i : Idx) : i.val < 24 → ((maskState i).1.card,(maskState i).2.card) = groupSizes (groupOf i) := by
  fin_cases i
  · exact class_correct_0
  · exact class_correct_1
  · exact class_correct_2
  · exact class_correct_3
  · exact class_correct_4
  · exact class_correct_5
  · exact class_correct_6
  · exact class_correct_7
  · exact class_correct_8
  · exact class_correct_9
  · exact class_correct_10
  · exact class_correct_11
  · exact class_correct_12
  · exact class_correct_13
  · exact class_correct_14
  · exact class_correct_15
  · exact class_correct_16
  · exact class_correct_17
  · exact class_correct_18
  · exact class_correct_19
  · exact class_correct_20
  · exact class_correct_21
  · exact class_correct_22
  · exact class_correct_23
  · exact class_correct_24

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_0 (g : Group) : (0 : Idx).val < 24 → coeff 0 (0 : Idx) g = if g = groupOf (0 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_1 (g : Group) : (1 : Idx).val < 24 → coeff 0 (1 : Idx) g = if g = groupOf (1 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_2 (g : Group) : (2 : Idx).val < 24 → coeff 0 (2 : Idx) g = if g = groupOf (2 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_3 (g : Group) : (3 : Idx).val < 24 → coeff 0 (3 : Idx) g = if g = groupOf (3 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_4 (g : Group) : (4 : Idx).val < 24 → coeff 0 (4 : Idx) g = if g = groupOf (4 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_5 (g : Group) : (5 : Idx).val < 24 → coeff 0 (5 : Idx) g = if g = groupOf (5 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_6 (g : Group) : (6 : Idx).val < 24 → coeff 0 (6 : Idx) g = if g = groupOf (6 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_7 (g : Group) : (7 : Idx).val < 24 → coeff 0 (7 : Idx) g = if g = groupOf (7 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_8 (g : Group) : (8 : Idx).val < 24 → coeff 0 (8 : Idx) g = if g = groupOf (8 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_9 (g : Group) : (9 : Idx).val < 24 → coeff 0 (9 : Idx) g = if g = groupOf (9 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_10 (g : Group) : (10 : Idx).val < 24 → coeff 0 (10 : Idx) g = if g = groupOf (10 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_11 (g : Group) : (11 : Idx).val < 24 → coeff 0 (11 : Idx) g = if g = groupOf (11 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_12 (g : Group) : (12 : Idx).val < 24 → coeff 0 (12 : Idx) g = if g = groupOf (12 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_13 (g : Group) : (13 : Idx).val < 24 → coeff 0 (13 : Idx) g = if g = groupOf (13 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_14 (g : Group) : (14 : Idx).val < 24 → coeff 0 (14 : Idx) g = if g = groupOf (14 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_15 (g : Group) : (15 : Idx).val < 24 → coeff 0 (15 : Idx) g = if g = groupOf (15 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_16 (g : Group) : (16 : Idx).val < 24 → coeff 0 (16 : Idx) g = if g = groupOf (16 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_17 (g : Group) : (17 : Idx).val < 24 → coeff 0 (17 : Idx) g = if g = groupOf (17 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_18 (g : Group) : (18 : Idx).val < 24 → coeff 0 (18 : Idx) g = if g = groupOf (18 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_19 (g : Group) : (19 : Idx).val < 24 → coeff 0 (19 : Idx) g = if g = groupOf (19 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_20 (g : Group) : (20 : Idx).val < 24 → coeff 0 (20 : Idx) g = if g = groupOf (20 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_21 (g : Group) : (21 : Idx).val < 24 → coeff 0 (21 : Idx) g = if g = groupOf (21 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_22 (g : Group) : (22 : Idx).val < 24 → coeff 0 (22 : Idx) g = if g = groupOf (22 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_23 (g : Group) : (23 : Idx).val < 24 → coeff 0 (23 : Idx) g = if g = groupOf (23 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_zero_24 (g : Group) : (24 : Idx).val < 24 → coeff 0 (24 : Idx) g = if g = groupOf (24 : Idx) then 1 else 0 := by
  fin_cases g <;> decide +kernel

theorem coeff_zero (i : Idx) : ∀ (g : Group), i.val < 24 → coeff 0 i g = if g = groupOf i then 1 else 0 := by
  fin_cases i
  · exact coeff_zero_0
  · exact coeff_zero_1
  · exact coeff_zero_2
  · exact coeff_zero_3
  · exact coeff_zero_4
  · exact coeff_zero_5
  · exact coeff_zero_6
  · exact coeff_zero_7
  · exact coeff_zero_8
  · exact coeff_zero_9
  · exact coeff_zero_10
  · exact coeff_zero_11
  · exact coeff_zero_12
  · exact coeff_zero_13
  · exact coeff_zero_14
  · exact coeff_zero_15
  · exact coeff_zero_16
  · exact coeff_zero_17
  · exact coeff_zero_18
  · exact coeff_zero_19
  · exact coeff_zero_20
  · exact coeff_zero_21
  · exact coeff_zero_22
  · exact coeff_zero_23
  · exact coeff_zero_24

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_0 (g : Group) : coeff ((0 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_1 (g : Group) : coeff ((0 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_2 (g : Group) : coeff ((0 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_3 (g : Group) : coeff ((0 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_4 (g : Group) : coeff ((0 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_5 (g : Group) : coeff ((0 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_6 (g : Group) : coeff ((0 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_7 (g : Group) : coeff ((0 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_8 (g : Group) : coeff ((0 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_9 (g : Group) : coeff ((0 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_10 (g : Group) : coeff ((0 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_11 (g : Group) : coeff ((0 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_12 (g : Group) : coeff ((0 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_13 (g : Group) : coeff ((0 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_14 (g : Group) : coeff ((0 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_15 (g : Group) : coeff ((0 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_16 (g : Group) : coeff ((0 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_17 (g : Group) : coeff ((0 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_18 (g : Group) : coeff ((0 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_19 (g : Group) : coeff ((0 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_20 (g : Group) : coeff ((0 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_21 (g : Group) : coeff ((0 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_22 (g : Group) : coeff ((0 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_23 (g : Group) : coeff ((0 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_0_24 (g : Group) : coeff ((0 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (0 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_0 (g : Group) : coeff ((1 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_1 (g : Group) : coeff ((1 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_2 (g : Group) : coeff ((1 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_3 (g : Group) : coeff ((1 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_4 (g : Group) : coeff ((1 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_5 (g : Group) : coeff ((1 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_6 (g : Group) : coeff ((1 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_7 (g : Group) : coeff ((1 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_8 (g : Group) : coeff ((1 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_9 (g : Group) : coeff ((1 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_10 (g : Group) : coeff ((1 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_11 (g : Group) : coeff ((1 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_12 (g : Group) : coeff ((1 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_13 (g : Group) : coeff ((1 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_14 (g : Group) : coeff ((1 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_15 (g : Group) : coeff ((1 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_16 (g : Group) : coeff ((1 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_17 (g : Group) : coeff ((1 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_18 (g : Group) : coeff ((1 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_19 (g : Group) : coeff ((1 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_20 (g : Group) : coeff ((1 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_21 (g : Group) : coeff ((1 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_22 (g : Group) : coeff ((1 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_23 (g : Group) : coeff ((1 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_1_24 (g : Group) : coeff ((1 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (1 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_0 (g : Group) : coeff ((2 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_1 (g : Group) : coeff ((2 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_2 (g : Group) : coeff ((2 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_3 (g : Group) : coeff ((2 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_4 (g : Group) : coeff ((2 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_5 (g : Group) : coeff ((2 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_6 (g : Group) : coeff ((2 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_7 (g : Group) : coeff ((2 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_8 (g : Group) : coeff ((2 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_9 (g : Group) : coeff ((2 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_10 (g : Group) : coeff ((2 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_11 (g : Group) : coeff ((2 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_12 (g : Group) : coeff ((2 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_13 (g : Group) : coeff ((2 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_14 (g : Group) : coeff ((2 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_15 (g : Group) : coeff ((2 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_16 (g : Group) : coeff ((2 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_17 (g : Group) : coeff ((2 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_18 (g : Group) : coeff ((2 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_19 (g : Group) : coeff ((2 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_20 (g : Group) : coeff ((2 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_21 (g : Group) : coeff ((2 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_22 (g : Group) : coeff ((2 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_23 (g : Group) : coeff ((2 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_2_24 (g : Group) : coeff ((2 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (2 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_0 (g : Group) : coeff ((3 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_1 (g : Group) : coeff ((3 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_2 (g : Group) : coeff ((3 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_3 (g : Group) : coeff ((3 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_4 (g : Group) : coeff ((3 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_5 (g : Group) : coeff ((3 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_6 (g : Group) : coeff ((3 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_7 (g : Group) : coeff ((3 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_8 (g : Group) : coeff ((3 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_9 (g : Group) : coeff ((3 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_10 (g : Group) : coeff ((3 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_11 (g : Group) : coeff ((3 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_12 (g : Group) : coeff ((3 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_13 (g : Group) : coeff ((3 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_14 (g : Group) : coeff ((3 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_15 (g : Group) : coeff ((3 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_16 (g : Group) : coeff ((3 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_17 (g : Group) : coeff ((3 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_18 (g : Group) : coeff ((3 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_19 (g : Group) : coeff ((3 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_20 (g : Group) : coeff ((3 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_21 (g : Group) : coeff ((3 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_22 (g : Group) : coeff ((3 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_23 (g : Group) : coeff ((3 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_3_24 (g : Group) : coeff ((3 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (3 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_0 (g : Group) : coeff ((4 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_1 (g : Group) : coeff ((4 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_2 (g : Group) : coeff ((4 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_3 (g : Group) : coeff ((4 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_4 (g : Group) : coeff ((4 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_5 (g : Group) : coeff ((4 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_6 (g : Group) : coeff ((4 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_7 (g : Group) : coeff ((4 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_8 (g : Group) : coeff ((4 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_9 (g : Group) : coeff ((4 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_10 (g : Group) : coeff ((4 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_11 (g : Group) : coeff ((4 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_12 (g : Group) : coeff ((4 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_13 (g : Group) : coeff ((4 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_14 (g : Group) : coeff ((4 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_15 (g : Group) : coeff ((4 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_16 (g : Group) : coeff ((4 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_17 (g : Group) : coeff ((4 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_18 (g : Group) : coeff ((4 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_19 (g : Group) : coeff ((4 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_20 (g : Group) : coeff ((4 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_21 (g : Group) : coeff ((4 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_22 (g : Group) : coeff ((4 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_23 (g : Group) : coeff ((4 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_4_24 (g : Group) : coeff ((4 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (4 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_0 (g : Group) : coeff ((5 : Fin 6).val+1) (0 : Idx) g = tr (0 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_1 (g : Group) : coeff ((5 : Fin 6).val+1) (1 : Idx) g = tr (1 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_2 (g : Group) : coeff ((5 : Fin 6).val+1) (2 : Idx) g = tr (2 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_3 (g : Group) : coeff ((5 : Fin 6).val+1) (3 : Idx) g = tr (3 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_4 (g : Group) : coeff ((5 : Fin 6).val+1) (4 : Idx) g = tr (4 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_5 (g : Group) : coeff ((5 : Fin 6).val+1) (5 : Idx) g = tr (5 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_6 (g : Group) : coeff ((5 : Fin 6).val+1) (6 : Idx) g = tr (6 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_7 (g : Group) : coeff ((5 : Fin 6).val+1) (7 : Idx) g = tr (7 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_8 (g : Group) : coeff ((5 : Fin 6).val+1) (8 : Idx) g = tr (8 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_9 (g : Group) : coeff ((5 : Fin 6).val+1) (9 : Idx) g = tr (9 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_10 (g : Group) : coeff ((5 : Fin 6).val+1) (10 : Idx) g = tr (10 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_11 (g : Group) : coeff ((5 : Fin 6).val+1) (11 : Idx) g = tr (11 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_12 (g : Group) : coeff ((5 : Fin 6).val+1) (12 : Idx) g = tr (12 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_13 (g : Group) : coeff ((5 : Fin 6).val+1) (13 : Idx) g = tr (13 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_14 (g : Group) : coeff ((5 : Fin 6).val+1) (14 : Idx) g = tr (14 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_15 (g : Group) : coeff ((5 : Fin 6).val+1) (15 : Idx) g = tr (15 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_16 (g : Group) : coeff ((5 : Fin 6).val+1) (16 : Idx) g = tr (16 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_17 (g : Group) : coeff ((5 : Fin 6).val+1) (17 : Idx) g = tr (17 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_18 (g : Group) : coeff ((5 : Fin 6).val+1) (18 : Idx) g = tr (18 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_19 (g : Group) : coeff ((5 : Fin 6).val+1) (19 : Idx) g = tr (19 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_20 (g : Group) : coeff ((5 : Fin 6).val+1) (20 : Idx) g = tr (20 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_21 (g : Group) : coeff ((5 : Fin 6).val+1) (21 : Idx) g = tr (21 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_22 (g : Group) : coeff ((5 : Fin 6).val+1) (22 : Idx) g = tr (22 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_23 (g : Group) : coeff ((5 : Fin 6).val+1) (23 : Idx) g = tr (23 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem coeff_succ_5_24 (g : Group) : coeff ((5 : Fin 6).val+1) (24 : Idx) g = tr (24 : Idx) (fun j => coeff (5 : Fin 6).val j g) := by
  fin_cases g <;> decide +kernel

theorem coeff_succ (k : Fin 6) (i : Idx) : ∀ (g : Group), coeff (k.val+1) i g = tr i (fun j => coeff k.val j g) := by
  fin_cases k <;> fin_cases i
  · exact coeff_succ_0_0
  · exact coeff_succ_0_1
  · exact coeff_succ_0_2
  · exact coeff_succ_0_3
  · exact coeff_succ_0_4
  · exact coeff_succ_0_5
  · exact coeff_succ_0_6
  · exact coeff_succ_0_7
  · exact coeff_succ_0_8
  · exact coeff_succ_0_9
  · exact coeff_succ_0_10
  · exact coeff_succ_0_11
  · exact coeff_succ_0_12
  · exact coeff_succ_0_13
  · exact coeff_succ_0_14
  · exact coeff_succ_0_15
  · exact coeff_succ_0_16
  · exact coeff_succ_0_17
  · exact coeff_succ_0_18
  · exact coeff_succ_0_19
  · exact coeff_succ_0_20
  · exact coeff_succ_0_21
  · exact coeff_succ_0_22
  · exact coeff_succ_0_23
  · exact coeff_succ_0_24
  · exact coeff_succ_1_0
  · exact coeff_succ_1_1
  · exact coeff_succ_1_2
  · exact coeff_succ_1_3
  · exact coeff_succ_1_4
  · exact coeff_succ_1_5
  · exact coeff_succ_1_6
  · exact coeff_succ_1_7
  · exact coeff_succ_1_8
  · exact coeff_succ_1_9
  · exact coeff_succ_1_10
  · exact coeff_succ_1_11
  · exact coeff_succ_1_12
  · exact coeff_succ_1_13
  · exact coeff_succ_1_14
  · exact coeff_succ_1_15
  · exact coeff_succ_1_16
  · exact coeff_succ_1_17
  · exact coeff_succ_1_18
  · exact coeff_succ_1_19
  · exact coeff_succ_1_20
  · exact coeff_succ_1_21
  · exact coeff_succ_1_22
  · exact coeff_succ_1_23
  · exact coeff_succ_1_24
  · exact coeff_succ_2_0
  · exact coeff_succ_2_1
  · exact coeff_succ_2_2
  · exact coeff_succ_2_3
  · exact coeff_succ_2_4
  · exact coeff_succ_2_5
  · exact coeff_succ_2_6
  · exact coeff_succ_2_7
  · exact coeff_succ_2_8
  · exact coeff_succ_2_9
  · exact coeff_succ_2_10
  · exact coeff_succ_2_11
  · exact coeff_succ_2_12
  · exact coeff_succ_2_13
  · exact coeff_succ_2_14
  · exact coeff_succ_2_15
  · exact coeff_succ_2_16
  · exact coeff_succ_2_17
  · exact coeff_succ_2_18
  · exact coeff_succ_2_19
  · exact coeff_succ_2_20
  · exact coeff_succ_2_21
  · exact coeff_succ_2_22
  · exact coeff_succ_2_23
  · exact coeff_succ_2_24
  · exact coeff_succ_3_0
  · exact coeff_succ_3_1
  · exact coeff_succ_3_2
  · exact coeff_succ_3_3
  · exact coeff_succ_3_4
  · exact coeff_succ_3_5
  · exact coeff_succ_3_6
  · exact coeff_succ_3_7
  · exact coeff_succ_3_8
  · exact coeff_succ_3_9
  · exact coeff_succ_3_10
  · exact coeff_succ_3_11
  · exact coeff_succ_3_12
  · exact coeff_succ_3_13
  · exact coeff_succ_3_14
  · exact coeff_succ_3_15
  · exact coeff_succ_3_16
  · exact coeff_succ_3_17
  · exact coeff_succ_3_18
  · exact coeff_succ_3_19
  · exact coeff_succ_3_20
  · exact coeff_succ_3_21
  · exact coeff_succ_3_22
  · exact coeff_succ_3_23
  · exact coeff_succ_3_24
  · exact coeff_succ_4_0
  · exact coeff_succ_4_1
  · exact coeff_succ_4_2
  · exact coeff_succ_4_3
  · exact coeff_succ_4_4
  · exact coeff_succ_4_5
  · exact coeff_succ_4_6
  · exact coeff_succ_4_7
  · exact coeff_succ_4_8
  · exact coeff_succ_4_9
  · exact coeff_succ_4_10
  · exact coeff_succ_4_11
  · exact coeff_succ_4_12
  · exact coeff_succ_4_13
  · exact coeff_succ_4_14
  · exact coeff_succ_4_15
  · exact coeff_succ_4_16
  · exact coeff_succ_4_17
  · exact coeff_succ_4_18
  · exact coeff_succ_4_19
  · exact coeff_succ_4_20
  · exact coeff_succ_4_21
  · exact coeff_succ_4_22
  · exact coeff_succ_4_23
  · exact coeff_succ_4_24
  · exact coeff_succ_5_0
  · exact coeff_succ_5_1
  · exact coeff_succ_5_2
  · exact coeff_succ_5_3
  · exact coeff_succ_5_4
  · exact coeff_succ_5_5
  · exact coeff_succ_5_6
  · exact coeff_succ_5_7
  · exact coeff_succ_5_8
  · exact coeff_succ_5_9
  · exact coeff_succ_5_10
  · exact coeff_succ_5_11
  · exact coeff_succ_5_12
  · exact coeff_succ_5_13
  · exact coeff_succ_5_14
  · exact coeff_succ_5_15
  · exact coeff_succ_5_16
  · exact coeff_succ_5_17
  · exact coeff_succ_5_18
  · exact coeff_succ_5_19
  · exact coeff_succ_5_20
  · exact coeff_succ_5_21
  · exact coeff_succ_5_22
  · exact coeff_succ_5_23
  · exact coeff_succ_5_24

set_option maxHeartbeats 4000000 in
private theorem annihilator_0 (g : Group) : (0 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (0 : Idx) g + 14 * (qWeight g * coeff 2 (0 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (0 : Idx) g) + 8 * coeff 0 (0 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_1 (g : Group) : (1 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (1 : Idx) g + 14 * (qWeight g * coeff 2 (1 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (1 : Idx) g) + 8 * coeff 0 (1 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_2 (g : Group) : (2 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (2 : Idx) g + 14 * (qWeight g * coeff 2 (2 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (2 : Idx) g) + 8 * coeff 0 (2 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_3 (g : Group) : (3 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (3 : Idx) g + 14 * (qWeight g * coeff 2 (3 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (3 : Idx) g) + 8 * coeff 0 (3 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_4 (g : Group) : (4 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (4 : Idx) g + 14 * (qWeight g * coeff 2 (4 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (4 : Idx) g) + 8 * coeff 0 (4 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_5 (g : Group) : (5 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (5 : Idx) g + 14 * (qWeight g * coeff 2 (5 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (5 : Idx) g) + 8 * coeff 0 (5 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_6 (g : Group) : (6 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (6 : Idx) g + 14 * (qWeight g * coeff 2 (6 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (6 : Idx) g) + 8 * coeff 0 (6 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_7 (g : Group) : (7 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (7 : Idx) g + 14 * (qWeight g * coeff 2 (7 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (7 : Idx) g) + 8 * coeff 0 (7 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_8 (g : Group) : (8 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (8 : Idx) g + 14 * (qWeight g * coeff 2 (8 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (8 : Idx) g) + 8 * coeff 0 (8 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_9 (g : Group) : (9 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (9 : Idx) g + 14 * (qWeight g * coeff 2 (9 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (9 : Idx) g) + 8 * coeff 0 (9 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_10 (g : Group) : (10 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (10 : Idx) g + 14 * (qWeight g * coeff 2 (10 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (10 : Idx) g) + 8 * coeff 0 (10 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_11 (g : Group) : (11 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (11 : Idx) g + 14 * (qWeight g * coeff 2 (11 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (11 : Idx) g) + 8 * coeff 0 (11 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_12 (g : Group) : (12 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (12 : Idx) g + 14 * (qWeight g * coeff 2 (12 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (12 : Idx) g) + 8 * coeff 0 (12 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_13 (g : Group) : (13 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (13 : Idx) g + 14 * (qWeight g * coeff 2 (13 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (13 : Idx) g) + 8 * coeff 0 (13 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_14 (g : Group) : (14 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (14 : Idx) g + 14 * (qWeight g * coeff 2 (14 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (14 : Idx) g) + 8 * coeff 0 (14 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_15 (g : Group) : (15 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (15 : Idx) g + 14 * (qWeight g * coeff 2 (15 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (15 : Idx) g) + 8 * coeff 0 (15 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_16 (g : Group) : (16 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (16 : Idx) g + 14 * (qWeight g * coeff 2 (16 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (16 : Idx) g) + 8 * coeff 0 (16 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_17 (g : Group) : (17 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (17 : Idx) g + 14 * (qWeight g * coeff 2 (17 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (17 : Idx) g) + 8 * coeff 0 (17 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_18 (g : Group) : (18 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (18 : Idx) g + 14 * (qWeight g * coeff 2 (18 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (18 : Idx) g) + 8 * coeff 0 (18 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_19 (g : Group) : (19 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (19 : Idx) g + 14 * (qWeight g * coeff 2 (19 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (19 : Idx) g) + 8 * coeff 0 (19 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_20 (g : Group) : (20 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (20 : Idx) g + 14 * (qWeight g * coeff 2 (20 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (20 : Idx) g) + 8 * coeff 0 (20 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_21 (g : Group) : (21 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (21 : Idx) g + 14 * (qWeight g * coeff 2 (21 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (21 : Idx) g) + 8 * coeff 0 (21 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_22 (g : Group) : (22 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (22 : Idx) g + 14 * (qWeight g * coeff 2 (22 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (22 : Idx) g) + 8 * coeff 0 (22 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_23 (g : Group) : (23 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (23 : Idx) g + 14 * (qWeight g * coeff 2 (23 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (23 : Idx) g) + 8 * coeff 0 (23 : Idx) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem annihilator_24 (g : Group) : (24 : Idx).val < 24 → qWeight g ^ 3 * coeff 6 (24 : Idx) g + 14 * (qWeight g * coeff 2 (24 : Idx) g) = 7 * (qWeight g ^ 2 * coeff 4 (24 : Idx) g) + 8 * coeff 0 (24 : Idx) g := by
  fin_cases g <;> decide +kernel

theorem annihilator (i : Idx) : ∀ (g : Group), i.val < 24 → qWeight g ^ 3 * coeff 6 i g + 14 * (qWeight g * coeff 2 i g) = 7 * (qWeight g ^ 2 * coeff 4 i g) + 8 * coeff 0 i g := by
  fin_cases i
  · exact annihilator_0
  · exact annihilator_1
  · exact annihilator_2
  · exact annihilator_3
  · exact annihilator_4
  · exact annihilator_5
  · exact annihilator_6
  · exact annihilator_7
  · exact annihilator_8
  · exact annihilator_9
  · exact annihilator_10
  · exact annihilator_11
  · exact annihilator_12
  · exact annihilator_13
  · exact annihilator_14
  · exact annihilator_15
  · exact annihilator_16
  · exact annihilator_17
  · exact annihilator_18
  · exact annihilator_19
  · exact annihilator_20
  · exact annihilator_21
  · exact annihilator_22
  · exact annihilator_23
  · exact annihilator_24

end Square27

namespace Square27

def rowWeight (width a b : ℕ) : ℕ :=
  ∏ i : Fin width, if i.val % 2 = 0 then a else b

theorem rowWeight_add_two (w a b : ℕ) :
    rowWeight (w+2) a b = rowWeight w a b * (a*b) := by
  unfold rowWeight
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  have h : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases h with h | h
  · simp [h,show (w+1)%2=1 by omega,Nat.mul_assoc]
  · simp [h,show (w+1)%2=0 by omega,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem ways_zero (w : ℕ) (u : State) :
    ways 0 w u = rowWeight (w+2) u.1.card u.2.card := by
  let e : {x : Grid 0 w // Valid u x} ≃ ((j : Fin (w+2)) → ↥(atColumn u j.val)) := {
    toFun := fun x j => ⟨x.val 0 j,x.property.1 j⟩
    invFun := fun r => ⟨fun _ j => (r j).val,fun j => (r j).property,fun i => Fin.elim0 i⟩
    left_inv := fun x => by ext i j; fin_cases i; rfl
    right_inv := fun r => rfl }
  calc
    ways 0 w u = Fintype.card ((j : Fin (w+2)) → ↥(atColumn u j.val)) := Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_pi]
      unfold rowWeight
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val % 2 = 0 <;> simp [atColumn,hi]

theorem ways_dead (h w : ℕ) (u : State) (hu : u.1=∅ ∨ u.2=∅) : ways h w u = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨x,hx⟩
  rcases hu with h₁ | h₂
  · have hh := hx.1 0
    simpa [atColumn,h₁] using hh
  · have hh := hx.1 (⟨1,by omega⟩ : Fin (w+2))
    simpa [atColumn,h₂] using hh

open OMA.S_oeis_a159227

private def encode (x : Sym) : Fin 28 := ⟨weight x,by fin_cases x <;> decide⟩

private def decode (x : Fin 28) : Sym :=
  if x=0 then 0 else if x=1 then 1 else if x=4 then 2 else if x=9 then 3 else
    if x=16 then 4 else 5

private theorem decode_encode : ∀ x : Sym, decode (encode x) = x := by decide +kernel
private theorem encode_decode : ∀ x : Fin 28, isSquare x.val → encode (decode x) = x := by
  decide +kernel
private theorem encoded_square : ∀ x : Sym, isSquare (encode x).val := by decide +kernel

private theorem from_valid {n : ℕ} {x : Grid (n+1) n} (hx : Valid start x) :
    isValid (fun i j => encode (x i j)) := by
  constructor
  · intro i j
    exact encoded_square _
  · intro i j hi hj
    exact hx.2 ⟨i,by omega⟩ ⟨j,by omega⟩

private theorem to_valid {n : ℕ} {x : Fin (n+2) → Fin (n+2) → Fin 28} (hx : isValid x) :
    Valid start (fun i j => decode (x i j)) := by
  constructor
  · intro j
    simp [atColumn,start]
  · intro i j
    have hs (i j : Fin (n+2)) : weight (decode (x i j)) = (x i j).val :=
      congrArg Fin.val (encode_decode _ (hx.1 i j))
    simp only [hs]
    exact hx.2 i.val j.val (by omega) (by omega)

theorem total_ways (n : ℕ) : total (n+2) = ways (n+1) n start := by
  let e : {x : Fin (n+2) → Fin (n+2) → Fin 28 // isValid x} ≃
      {x : Grid (n+1) n // Valid start x} := {
    toFun := fun x => ⟨fun i j => decode (x.val i j),to_valid x.property⟩
    invFun := fun x => ⟨fun i j => encode (x.val i j),from_valid x.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      funext i j
      exact encode_decode _ (x.property.1 i j)
    right_inv := fun x => by
      apply Subtype.ext
      funext i j
      exact decode_encode _ }
  simpa [total,ways,Fintype.card_subtype] using Fintype.card_congr e

end Square27

noncomputable section
namespace Square27
namespace RowDelete

private def sumAt (s : Fin 28) (j : ℕ) : ℕ :=
  if j % 2 = 0 then s.val else 27 - s.val

private theorem consecutive (s : Fin 28) (j : ℕ) : sumAt s j + sumAt s (j+1) = 27 := by
  have hs := s.isLt
  unfold sumAt
  split <;> split <;> omega

private def columnSum {h w : ℕ} (x : Grid (h+1) w) (j : Fin (w+2)) : ℕ :=
  weight (x 0 j) + weight (x (Fin.succ 0) j)

private def dropRow {h w : ℕ} (x : Grid (h+1) w) : Grid h w :=
  fun i j => x i.succ j

private theorem consecutive_columns {h w : ℕ} {u : State} {x : Grid (h+1) w}
    (hx : Valid u x) (j : Fin (w+1)) :
    columnSum x j.castSucc + columnSum x j.succ = 27 := by
  have hh := hx.2 0 j
  change weight (x 0 j.castSucc) + weight (x 0 j.succ) +
    weight (x (Fin.succ 0) j.castSucc) + weight (x (Fin.succ 0) j.succ) = 27 at hh
  unfold columnSum
  omega

private def firstSum {h w : ℕ} {u : State} {x : Grid (h+1) w} (hx : Valid u x) : Fin 28 :=
  ⟨columnSum x 0, by
    have hh := consecutive_columns hx 0
    change columnSum x 0 + _ = 27 at hh
    omega⟩

private theorem columns_alternate {h w : ℕ} {u : State} {x : Grid (h+1) w}
    (hx : Valid u x) (j : Fin (w+2)) :
    columnSum x j = sumAt (firstSum hx) j.val := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have prev := consecutive_columns hx i
    have hh := consecutive (firstSum hx) i.val
    change columnSum x i.castSucc = sumAt (firstSum hx) i.val at ih
    change columnSum x i.succ = sumAt (firstSum hx) (i.val+1)
    omega

private theorem mem_next_iff (u : State) (s : Fin 28) (j : ℕ) (y : Sym) :
    y ∈ atColumn (next u s) j ↔
      ∃ v ∈ atColumn u j, weight y + weight v = sumAt s j := by
  by_cases hj : j % 2 = 0 <;> simp [atColumn,next,step,sumAt,hj]

private theorem drop_valid {h w : ℕ} {u : State} {x : Grid (h+1) w}
    (hx : Valid u x) : Valid (next u (firstSum hx)) (dropRow x) := by
  constructor
  · intro j
    apply (mem_next_iff ..).2
    exact ⟨x 0 j,hx.1 j,by simpa [columnSum,dropRow,add_comm] using columns_alternate hx j⟩
  · intro i j
    exact hx.2 i.succ j

private def splitRow {h w : ℕ} {u : State} (x : {x : Grid (h+1) w // Valid u x}) :
    Σ s : Fin 28, {y : Grid h w // Valid (next u s) y} :=
  ⟨firstSum x.property,dropRow x.val,drop_valid x.property⟩

private theorem split_injective {h w : ℕ} {u : State} :
    Function.Injective (splitRow (h:=h) (w:=w) (u:=u)) := by
  intro x y he
  have hs := congrArg Sigma.fst he
  have hd := congrArg (fun p : Σ s : Fin 28, {z : Grid h w // Valid (next u s) z} => p.2.val) he
  change firstSum x.property = firstSum y.property at hs
  change dropRow x.val = dropRow y.val at hd
  apply Subtype.ext
  funext i j
  cases i using Fin.cases with
  | zero =>
    have hc := columns_alternate x.property j
    rw [hs,← columns_alternate y.property j] at hc
    have hb := congrFun (congrFun hd 0) j
    change x.val (Fin.succ 0) j = y.val (Fin.succ 0) j at hb
    unfold columnSum at hc
    rw [hb] at hc
    apply Fin.ext
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel hc)
  | succ i => exact congrFun (congrFun hd i) j

private theorem split_surjective {h w : ℕ} {u : State} :
    Function.Surjective (splitRow (h:=h) (w:=w) (u:=u)) := by
  rintro ⟨s,y,hy⟩
  have ex (j : Fin (w+2)) := (mem_next_iff u s j.val (y 0 j)).1 (hy.1 j)
  choose top hmem hsum using ex
  let x : Grid (h+1) w := Fin.cases top y
  have hcol (j : Fin (w+2)) : columnSum x j = sumAt s j.val := by
    change weight (top j) + weight (y 0 j) = sumAt s j.val
    rw [add_comm]
    exact hsum j
  have hx : Valid u x := by
    constructor
    · intro j
      exact hmem j
    · intro i j
      cases i using Fin.cases with
      | zero =>
        have h0 := hcol j.castSucc
        have h1 := hcol j.succ
        have total := consecutive s j.val
        change columnSum x j.castSucc = sumAt s j.val at h0
        change columnSum x j.succ = sumAt s (j.val+1) at h1
        change weight (x 0 j.castSucc) + weight (x 0 j.succ) +
          weight (x (Fin.succ 0) j.castSucc) + weight (x (Fin.succ 0) j.succ) = 27
        unfold columnSum at h0 h1
        omega
      | succ i => exact hy.2 i j
  have hs : firstSum hx = s := Fin.ext (by simpa [firstSum,sumAt] using hcol 0)
  refine ⟨⟨x,hx⟩,?_⟩
  apply Sigma.ext hs
  apply (Subtype.heq_iff_coe_eq (fun z => by
    change Valid (next u (firstSum hx)) z ↔ Valid (next u s) z
    rw [hs])).mpr
  rfl

theorem ways_succ (h w : ℕ) (u : State) :
    ways (h+1) w u = ∑ s : Fin 28, ways h w (next u s) := by
  classical
  let e := Equiv.ofBijective (splitRow (h:=h) (w:=w) (u:=u)) ⟨split_injective,split_surjective⟩
  simpa [ways,Fintype.card_sigma] using Fintype.card_congr e

end RowDelete

theorem ways_succ (h w : ℕ) (u : State) :
    ways (h+1) w u = ∑ s : Fin 28, ways h w (next u s) :=
  RowDelete.ways_succ h w u

end Square27

namespace Square27

private def rowMass (w : ℕ) (g : Group) :=
  rowWeight (w+2) (groupSizes g).1 (groupSizes g).2

private theorem mass_two (w : ℕ) (g : Group) :
    rowMass (w+2) g = rowMass w g * qWeight g :=
  rowWeight_add_two (w+2) _ _

private theorem mass_four (w : ℕ) (g : Group) :
    rowMass (w+4) g = rowMass w g * qWeight g ^ 2 := by
  change rowMass ((w+2)+2) g = _
  rw [mass_two,mass_two]
  ring

private theorem mass_six (w : ℕ) (g : Group) :
    rowMass (w+6) g = rowMass w g * qWeight g ^ 3 := by
  change rowMass ((w+4)+2) g = _
  rw [mass_two,mass_four]
  ring

private theorem filter_dead (l : List State) (h w : ℕ) :
    (l.map (ways h w)).sum = ((l.filter live).map (ways h w)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases hu : u.1 = ∅ ∨ u.2 = ∅
    · rcases hu with he | he <;>
        simp [live,he,ways_dead h w u (by tauto),ih]
    · have h₁ : u.1 ≠ ∅ := fun h => hu (.inl h)
      have h₂ : u.2 ≠ ∅ := fun h => hu (.inr h)
      simp [live,h₁,h₂,ih]

abbrev SuccessorRule := ∀ h w u, ways (h+1) w u = ∑ s : Fin 28, ways h w (next u s)

private theorem transition_of_rule (hr : SuccessorRule) (h w : ℕ) (i : Idx) :
    ways (h+1) w (maskState i) = tr i (fun j => ways h w (maskState j)) := by
  rw [hr]
  calc
    _ = ((List.ofFn (next (maskState i))).map (ways h w)).sum := by rw [List.map_ofFn,List.sum_ofFn]; try rfl
    _ = _ := by rw [filter_dead (List.ofFn (next (maskState i))) h w,valid_edges i]; exact congrArg List.sum List.map_map

private theorem tr_congr (i : Idx) {f g : Idx → ℕ} (h : ∀ j ∈ edges i, f j = g j) :
    tr i f = tr i g := congrArg List.sum (List.map_congr_left h)

private theorem tr_mix (i : Idx) (a : Idx → Group → ℕ) (b : Group → ℕ) :
    tr i (fun j => ∑ g, a j g * b g) = ∑ g, tr i (fun j => a j g) * b g := by
  unfold tr
  generalize edges i = l
  induction l with
  | nil => simp
  | cons j l ih => simp [ih,Nat.add_mul,Finset.sum_add_distrib]

private theorem small (hr : SuccessorRule) (k : ℕ) (hk : k ≤ 6) (w : ℕ) (i : Idx)
    (hi : 0 < k ∨ i.val < 24) :
    ways k w (maskState i) = ∑ g, coeff k i g * rowMass w g := by
  induction k generalizing i with
  | zero =>
    have hin : i.val < 24 := hi.resolve_left (by decide)
    have hs := class_correct i hin
    have h₁ := congrArg Prod.fst hs
    have h₂ := congrArg Prod.snd hs
    rw [ways_zero]
    simp [coeff_zero i _ hin,rowMass,← h₁,← h₂]
  | succ k ih =>
    rw [transition_of_rule hr]
    calc
      _ = tr i (fun j => ∑ g, coeff k j g * rowMass w g) :=
        tr_congr _ (fun j hj => ih (by omega) j (.inr (edges_interior i j hj)))
      _ = _ := by
        rw [tr_mix]
        apply Finset.sum_congr rfl
        intro g _
        rw [coeff_succ ⟨k,by omega⟩ i g]

private theorem tr_identity (i : Idx) (a b c d : Idx → ℕ)
    (h : ∀ j ∈ edges i, a j + 14*b j = 7*c j + 8*d j) :
    tr i a + 14*tr i b = 7*tr i c + 8*tr i d := by
  unfold tr
  generalize edges i = l at *
  induction l with
  | nil => simp
  | cons j l ih =>
    have h₁ := h j (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem base_identity (hr : SuccessorRule) (w : ℕ) (i : Idx) (hi : i.val < 24) :
    ways 6 (w+6) (maskState i) + 14*ways 2 (w+2) (maskState i) =
      7*ways 4 (w+4) (maskState i) + 8*ways 0 w (maskState i) := by
  rw [small hr 6 (by decide) _ _ (.inr hi),small hr 4 (by decide) _ _ (.inr hi),
    small hr 2 (by decide) _ _ (.inr hi),small hr 0 (by decide) _ _ (.inr hi)]
  simp only [mass_six,mass_four,mass_two,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  have h := congrArg (· * rowMass w g) (annihilator i g hi)
  nlinarith only [h]

private theorem rec_all_succ (hr : SuccessorRule) (h w : ℕ) (i : Idx) :
    ways (h+1+6) (w+6) (maskState i) + 14*ways (h+1+2) (w+2) (maskState i) =
      7*ways (h+1+4) (w+4) (maskState i) + 8*ways (h+1) w (maskState i) := by
  induction h generalizing i with
  | zero =>
    rw [transition_of_rule hr 6,transition_of_rule hr 4,
      transition_of_rule hr 2,transition_of_rule hr 0]
    apply tr_identity
    exact fun j hj => base_identity hr w j (edges_interior i j hj)
  | succ h ih =>
    rw [transition_of_rule hr (h+1+6),transition_of_rule hr (h+1+4),
      transition_of_rule hr (h+1+2),transition_of_rule hr (h+1)]
    apply tr_identity
    exact fun j _ => ih j

open OMA.S_oeis_a159227

theorem total_rec_of_rule (hr : SuccessorRule) (t : ℕ) :
    total (t+2+6) + 14*total (t+2+2) = 7*total (t+2+4) + 8*total (t+2) := by
  have h := rec_all_succ hr t t 24
  rw [mask_start] at h
  simpa only [total_ways] using h

theorem total_seeds_of_rule (hr : SuccessorRule) :
    total 2=28 ∧ total 3=88 ∧ total 4=180 ∧ total 5=412 ∧ total 6=772 ∧ total 7=1684 := by
  have seed (w : ℕ) (hw : w+1 ≤ 6) :
      total (w+2) = ∑ g, coeff (w+1) 24 g * rowMass w g := by
    rw [total_ways,← mask_start,small hr _ hw _ _ (.inl (by omega))]
  constructor; · rw [seed 0 (by decide)]; decide +kernel
  constructor; · rw [seed 1 (by decide)]; decide +kernel
  constructor; · rw [seed 2 (by decide)]; decide +kernel
  constructor; · rw [seed 3 (by decide)]; decide +kernel
  constructor; · rw [seed 4 (by decide)]; decide +kernel
  rw [seed 5 (by decide)]
  decide +kernel

end Square27

open PowerSeries

namespace SquareArraySeries

/-- Convert the sixth-order recurrence for square array counts into the proposed series. -/
theorem of_recurrence (a : ℕ → ℚ)
    (h0 : a 0 = 0) (h1 : a 1 = 0) (h2 : a 2 = 7) (h3 : a 3 = 22)
    (h4 : a 4 = 45) (h5 : a 5 = 103) (h6 : a 6 = 193) (h7 : a 7 = 421)
    (rec : ∀ n, 2 ≤ n → a (n + 6) - 7 * a (n + 4) + 14 * a (n + 2) - 8 * a n = 0) :
    PowerSeries.mk a * ((X - 1) * (2 * X + 1) * (2 * X - 1) * (2 * X ^ 2 - 1)) =
      X ^ 2 * (-7 - 8 * X ^ 4 + 32 * X ^ 3 + 19 * X ^ 2 - 15 * X) := by
  let f := PowerSeries.mk a
  let x : PowerSeries ℚ := X
  have unit_ne : x + 1 ≠ 0 := by
    intro h
    have h' := congrArg (coeff (R := ℚ) 0) h
    simp [x] at h'
  apply mul_right_cancel₀ unit_ne
  change f * ((x - 1) * (2 * x + 1) * (2 * x - 1) * (2 * x ^ 2 - 1)) * (x + 1) =
    x ^ 2 * (-7 - 8 * x ^ 4 + 32 * x ^ 3 + 19 * x ^ 2 - 15 * x) * (x + 1)
  have left : f * ((x - 1) * (2 * x + 1) * (2 * x - 1) * (2 * x ^ 2 - 1)) * (x + 1) =
      C (8 : ℚ) * (f * x ^ 6) - C (14 : ℚ) * (f * x ^ 4) + C (7 : ℚ) * (f * x ^ 2) - f := by
    simp only [map_ofNat]
    ring
  have right : x ^ 2 * (-7 - 8 * x ^ 4 + 32 * x ^ 3 + 19 * x ^ 2 - 15 * x) * (x + 1) =
      -(C (7 : ℚ) * x ^ 2) - C (22 : ℚ) * x ^ 3 + C (4 : ℚ) * x ^ 4 +
      C (51 : ℚ) * x ^ 5 + C (24 : ℚ) * x ^ 6 - C (8 : ℚ) * x ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [left, right]
  apply PowerSeries.ext
  intro k
  simp only [x, f, map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 8
  · interval_cases k <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7]
  · have hr := rec (k - 6) (by omega)
    rw [show k - 6 + 6 = k by omega, show k - 6 + 4 = k - 2 by omega,
      show k - 6 + 2 = k - 4 by omega] at hr
    simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero, neg_zero]
    linarith

end SquareArraySeries

open PowerSeries OMA.S_oeis_a159227

namespace Square27

theorem series_from_total
    (steps : ∀ t, total (t+2+6) + 14*total (t+2+2) = 7*total (t+2+4) + 8*total (t+2))
    (seeds : total 2=28 ∧ total 3=88 ∧ total 4=180 ∧ total 5=412 ∧
      total 6=772 ∧ total 7=1684) :
    PowerSeries.mk (fun k => (a k : ℚ)) *
      ((X - 1) * (2 * X + 1) * (2 * X - 1) * (2 * X ^ 2 - 1)) =
      X ^ 2 * (-7 - 8 * X ^ 4 + 32 * X ^ 3 + 19 * X ^ 2 - 15 * X) := by
  obtain ⟨s2,s3,s4,s5,s6,s7⟩ := seeds
  have hm (k : ℕ) : 2 ≤ k → total k % 4 = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hsmall : k < 8
      · interval_cases k <;> simp_all
      · let t := k - 8
        have h2 := ih (t+2) (by dsimp [t]; omega) (by omega)
        have h4 := ih (t+2+2) (by dsimp [t]; omega) (by omega)
        have h6 := ih (t+2+4) (by dsimp [t]; omega) (by omega)
        have hr := steps t
        rw [show t+2+6 = k by dsimp [t]; omega] at hr
        omega
  apply SquareArraySeries.of_recurrence
  · rfl
  · rfl
  · simp [a,s2]
  · simp [a,s3]
  · simp [a,s4]
  · simp [a,s5]
  · simp [a,s6]
  · simp [a,s7]
  · intro k hk
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hr := steps t
    rw [Nat.add_comm t 2] at hr
    have h2 := hm (2+t) (by omega)
    have h4 := hm (2+t+2) (by omega)
    have h6 := hm (2+t+4) (by omega)
    have h8 := hm (2+t+6) (by omega)
    have ha (i : ℕ) (hi : 2 ≤ i) : a i = total i / 4 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm]
      rfl
    have nat_eq : a (2+t+6) + 14*a (2+t+2) = 7*a (2+t+4) + 8*a (2+t) := by
      rw [ha _ (by omega),ha _ (by omega),ha _ (by omega),ha _ (by omega)]
      omega
    have rat_eq : (a (2+t+6) : ℚ) + 14*a (2+t+2) = 7*a (2+t+4) + 8*a (2+t) := by
      exact_mod_cast nat_eq
    linarith

end Square27

theorem OMA.solution : type_of% @OMA.S_oeis_a159227.main :=
  Square27.series_from_total (Square27.total_rec_of_rule Square27.ways_succ)
    (Square27.total_seeds_of_rule Square27.ways_succ)
