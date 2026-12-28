import Stream

namespace Strip

def wide5 : Rule := ⟨5,5,16,
  [0,5,2,3,4,4,1,2,3,4,0,1,2,3,4,4],
  [0,1,2,3,4]⟩

def wide7 : Rule := ⟨7,7,11,
  [0,7,2,5,4,3,2,4,3,2,5],
  [0,3,2,1,4,3,2]⟩

def wide9 : Rule := ⟨9,17,28,
  [0,9,2,3,4,5,2,3,4,5,2,3,4,5,6,3,4,4,1,6,3,4,5,6,3,4,5,6],
  [4,5,2,3,4,5,2,3,4,5,2,3,4,5,6,3,4]⟩

def wide11 : Rule := ⟨11,35,23,
  [0,11,2,5,4,3,2,5,4,3,6,5,4,3,6,5,4,3,6,5,4,3,2],
  [4,3,6,5,4,3,6,5,4,3,6,5,4,3,6,5,4,3,6,5,4,3,6,5,4,3,6,5,4,7,6,5,4,7,6]⟩

theorem v5 : wide5.Valid := by constructor <;> decide
theorem v7 : wide7.Valid := by constructor <;> decide
theorem v9 : wide9.Valid := by constructor <;> decide
theorem v11 : wide11.Valid := by constructor <;> decide

end Strip
