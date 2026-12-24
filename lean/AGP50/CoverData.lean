module

public import AGP50.CoverStrips

/-!
# The cells of the cover (written by a program; Lean checks every cell)

For each slab: its strips from left to right, each with its right end and its cells from bottom to
top; a cell is given by the heights of its upper side at the left and right end of the strip and by
the number of the guard (0 left, 1 middle, 2 right) that sees all of it.  `⟨a, b⟩` is `a + b√5`.
-/

@[expose] public section

namespace AGP50

def strips0 : List Strip :=
  [(⟨-113/5, 0⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips0_ok : slabCheck ⟨-49/2, -113/5, -27/5, 23/2⟩ strips0 = true := by decide +kernel

def strips1 : List Strip :=
  [(⟨-45/2, 0⟩, [(⟨27/2, 0⟩, ⟨27/2, 0⟩, 0)])]

theorem strips1_ok : slabCheck ⟨-113/5, -45/2, -27/5, 27/2⟩ strips1 = true := by decide +kernel

def strips2 : List Strip :=
  [(⟨-112/5, 0⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips2_ok : slabCheck ⟨-45/2, -112/5, -37/5, 23/2⟩ strips2 = true := by decide +kernel

def strips3 : List Strip :=
  [(⟨-6097721/280400, 0⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips3_ok : slabCheck ⟨-112/5, -6097721/280400, -27/5, 23/2⟩ strips3 = true := by decide +kernel

def strips4 : List Strip :=
  [(⟨-19782403789/938814250, 187712099/4694071250⟩, [(⟨3130918/133925, 0⟩, ⟨3130918/133925, 0⟩, 1)]),
      (⟨-84577/6484, 0⟩, [(⟨3130918/133925, 0⟩, ⟨3130918/133925, 0⟩, 0)])]

theorem strips4_ok : slabCheck ⟨-6097721/280400, -84577/6484, -27/5, 3130918/133925⟩ strips4 = true := by decide +kernel

def strips5 : List Strip :=
  [(⟨-52/5, 0⟩, [(⟨6623219949/458574416, 5057303/458574416⟩, ⟨23/2, 0⟩, 1), (⟨3130918/133925, 0⟩, ⟨3130918/133925, 0⟩, 0)])]

theorem strips5_ok : slabCheck ⟨-84577/6484, -52/5, -124508/17721, 3130918/133925⟩ strips5 = true := by decide +kernel

def strips6 : List Strip :=
  [(⟨-2145744620/315983151, -464923571/315983151⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 1)]),
      (⟨-43/5, 0⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips6_ok : slabCheck ⟨-52/5, -43/5, -124508/17721, 23/2⟩ strips6 = true := by decide +kernel

def strips7 : List Strip :=
  [(⟨-27/4, 0⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips7_ok : slabCheck ⟨-43/5, -27/4, -27/5, 23/2⟩ strips7 = true := by decide +kernel

def strips8 : List Strip :=
  [(⟨-348753/62089, 21273/124178⟩, [(⟨23/2, 0⟩, ⟨23/2, 0⟩, 1)]),
      (⟨-9/2, 0⟩, [(⟨23/2, 0⟩, ⟨47/5, 0⟩, 1), (⟨23/2, 0⟩, ⟨23/2, 0⟩, 0)])]

theorem strips8_ok : slabCheck ⟨-27/4, -9/2, -37/4, 23/2⟩ strips8 = true := by decide +kernel

def strips9 : List Strip :=
  [(⟨-37409/8564, 0⟩, [(⟨47/5, 0⟩, ⟨47/5, 0⟩, 1)])]

theorem strips9_ok : slabCheck ⟨-9/2, -37409/8564, -37/4, 47/5⟩ strips9 = true := by decide +kernel

def strips10 : List Strip :=
  [(⟨-37968815/12270071, 1096767/12270071⟩, [(⟨58348/5731, 0⟩, ⟨58348/5731, 0⟩, 1)]),
      (⟨-14/5, 0⟩, [(⟨58348/5731, 0⟩, ⟨47/5, 0⟩, 1), (⟨58348/5731, 0⟩, ⟨58348/5731, 0⟩, 0)])]

theorem strips10_ok : slabCheck ⟨-37409/8564, -14/5, -37/4, 58348/5731⟩ strips10 = true := by decide +kernel

def strips11 : List Strip :=
  [(⟨-11/5, 0⟩, [(⟨47/5, 0⟩, ⟨47/5, 0⟩, 1)])]

theorem strips11_ok : slabCheck ⟨-14/5, -11/5, -37/4, 47/5⟩ strips11 = true := by decide +kernel

def strips12 : List Strip :=
  [(⟨17/4, -11/4⟩, [(⟨57/5, 0⟩, ⟨57/5, 0⟩, 1)]),
      (⟨-8/5, 0⟩, [(⟨57/5, 0⟩, ⟨57/5, 0⟩, 1)])]

theorem strips12_ok : slabCheck ⟨-11/5, -8/5, -37/4, 57/5⟩ strips12 = true := by decide +kernel

def strips13 : List Strip :=
  [(⟨13/10, 0⟩, [(⟨47/5, 0⟩, ⟨47/5, 0⟩, 1)])]

theorem strips13_ok : slabCheck ⟨-8/5, 13/10, -37/4, 47/5⟩ strips13 = true := by decide +kernel

def strips14 : List Strip :=
  [(⟨7/4, 0⟩, [(⟨29/4, 0⟩, ⟨29/4, 0⟩, 1)])]

theorem strips14_ok : slabCheck ⟨13/10, 7/4, -37/4, 29/4⟩ strips14 = true := by decide +kernel

def strips15 : List Strip :=
  [(⟨1271/528, 5899/3960⟩, [(⟨391/30, 0⟩, ⟨391/30, 0⟩, 2)]),
      (⟨8, 0⟩, [(⟨391/30, 0⟩, ⟨391/30, 0⟩, 1)])]

theorem strips15_ok : slabCheck ⟨7/4, 8, -37/4, 391/30⟩ strips15 = true := by decide +kernel

def strips16 : List Strip :=
  [(⟨518/55, -18/275⟩, [(⟨29051/2788, 1473/3485⟩, ⟨671843/69700, 6141/17425⟩, 2), (⟨391/30, 0⟩, ⟨391/30, 0⟩, 1)]),
      (⟨118/11, 0⟩, [(⟨391/30, 0⟩, ⟨391/30, 0⟩, 1)])]

theorem strips16_ok : slabCheck ⟨8, 118/11, -1069/100, 391/30⟩ strips16 = true := by decide +kernel

def strips17 : List Strip :=
  [(⟨1195/88, 0⟩, [(⟨391/30, 0⟩, ⟨391/30, 0⟩, 1)])]

theorem strips17_ok : slabCheck ⟨118/11, 1195/88, -37/4, 391/30⟩ strips17 = true := by decide +kernel

def strips18 : List Strip :=
  [(⟨107/5, 0⟩, [(⟨29/4, 0⟩, ⟨29/4, 0⟩, 0)])]

theorem strips18_ok : slabCheck ⟨1195/88, 107/5, -37/4, 29/4⟩ strips18 = true := by decide +kernel

def strips19 : List Strip :=
  [(⟨43/2, 0⟩, [(⟨29/4, 0⟩, ⟨29/4, 0⟩, 2)])]

theorem strips19_ok : slabCheck ⟨107/5, 43/2, -45/4, 29/4⟩ strips19 = true := by decide +kernel

def strips20 : List Strip :=
  [(⟨108/5, 0⟩, [(⟨37/4, 0⟩, ⟨37/4, 0⟩, 2)])]

theorem strips20_ok : slabCheck ⟨43/2, 108/5, -37/4, 37/4⟩ strips20 = true := by decide +kernel

def strips21 : List Strip :=
  [(⟨93/4, 0⟩, [(⟨29/4, 0⟩, ⟨29/4, 0⟩, 0)])]

theorem strips21_ok : slabCheck ⟨108/5, 93/4, -37/4, 29/4⟩ strips21 = true := by decide +kernel

/-- All slabs with their strips. -/
def coverData : List (Box × List Strip) :=
  [(⟨-49/2, -113/5, -27/5, 23/2⟩, strips0),
   (⟨-113/5, -45/2, -27/5, 27/2⟩, strips1),
   (⟨-45/2, -112/5, -37/5, 23/2⟩, strips2),
   (⟨-112/5, -6097721/280400, -27/5, 23/2⟩, strips3),
   (⟨-6097721/280400, -84577/6484, -27/5, 3130918/133925⟩, strips4),
   (⟨-84577/6484, -52/5, -124508/17721, 3130918/133925⟩, strips5),
   (⟨-52/5, -43/5, -124508/17721, 23/2⟩, strips6),
   (⟨-43/5, -27/4, -27/5, 23/2⟩, strips7),
   (⟨-27/4, -9/2, -37/4, 23/2⟩, strips8),
   (⟨-9/2, -37409/8564, -37/4, 47/5⟩, strips9),
   (⟨-37409/8564, -14/5, -37/4, 58348/5731⟩, strips10),
   (⟨-14/5, -11/5, -37/4, 47/5⟩, strips11),
   (⟨-11/5, -8/5, -37/4, 57/5⟩, strips12),
   (⟨-8/5, 13/10, -37/4, 47/5⟩, strips13),
   (⟨13/10, 7/4, -37/4, 29/4⟩, strips14),
   (⟨7/4, 8, -37/4, 391/30⟩, strips15),
   (⟨8, 118/11, -1069/100, 391/30⟩, strips16),
   (⟨118/11, 1195/88, -37/4, 391/30⟩, strips17),
   (⟨1195/88, 107/5, -37/4, 29/4⟩, strips18),
   (⟨107/5, 43/2, -45/4, 29/4⟩, strips19),
   (⟨43/2, 108/5, -37/4, 37/4⟩, strips20),
   (⟨108/5, 93/4, -37/4, 29/4⟩, strips21)]

theorem coverData_ok : ∀ e ∈ coverData, slabCheck e.1 e.2 = true := by
  intro e he
  simp only [coverData, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strips0_ok
  · exact strips1_ok
  · exact strips2_ok
  · exact strips3_ok
  · exact strips4_ok
  · exact strips5_ok
  · exact strips6_ok
  · exact strips7_ok
  · exact strips8_ok
  · exact strips9_ok
  · exact strips10_ok
  · exact strips11_ok
  · exact strips12_ok
  · exact strips13_ok
  · exact strips14_ok
  · exact strips15_ok
  · exact strips16_ok
  · exact strips17_ok
  · exact strips18_ok
  · exact strips19_ok
  · exact strips20_ok
  · exact strips21_ok

theorem coverData_slabs : slabs = coverData.map Prod.fst := rfl

end AGP50
