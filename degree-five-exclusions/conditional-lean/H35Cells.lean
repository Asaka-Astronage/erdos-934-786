import H35DemandProof

namespace H35Label
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
private theorem row0 : cellsCheck (0 : Fin 50)=true := by decide +kernel
private theorem row1 : cellsCheck (1 : Fin 50)=true := by decide +kernel
private theorem row2 : cellsCheck (2 : Fin 50)=true := by decide +kernel
private theorem row3 : cellsCheck (3 : Fin 50)=true := by decide +kernel
private theorem row4 : cellsCheck (4 : Fin 50)=true := by decide +kernel
private theorem row5 : cellsCheck (5 : Fin 50)=true := by decide +kernel
private theorem row6 : cellsCheck (6 : Fin 50)=true := by decide +kernel
private theorem row7 : cellsCheck (7 : Fin 50)=true := by decide +kernel
private theorem row8 : cellsCheck (8 : Fin 50)=true := by decide +kernel
private theorem row9 : cellsCheck (9 : Fin 50)=true := by decide +kernel
private theorem row10 : cellsCheck (10 : Fin 50)=true := by decide +kernel
private theorem row11 : cellsCheck (11 : Fin 50)=true := by decide +kernel
private theorem row12 : cellsCheck (12 : Fin 50)=true := by decide +kernel
private theorem row13 : cellsCheck (13 : Fin 50)=true := by decide +kernel
private theorem row14 : cellsCheck (14 : Fin 50)=true := by decide +kernel
private theorem row15 : cellsCheck (15 : Fin 50)=true := by decide +kernel
private theorem row16 : cellsCheck (16 : Fin 50)=true := by decide +kernel
private theorem row17 : cellsCheck (17 : Fin 50)=true := by decide +kernel
private theorem row18 : cellsCheck (18 : Fin 50)=true := by decide +kernel
private theorem row19 : cellsCheck (19 : Fin 50)=true := by decide +kernel
private theorem row20 : cellsCheck (20 : Fin 50)=true := by decide +kernel
private theorem row21 : cellsCheck (21 : Fin 50)=true := by decide +kernel
private theorem row22 : cellsCheck (22 : Fin 50)=true := by decide +kernel
private theorem row23 : cellsCheck (23 : Fin 50)=true := by decide +kernel
private theorem row24 : cellsCheck (24 : Fin 50)=true := by decide +kernel
private theorem row25 : cellsCheck (25 : Fin 50)=true := by decide +kernel
private theorem row26 : cellsCheck (26 : Fin 50)=true := by decide +kernel
private theorem row27 : cellsCheck (27 : Fin 50)=true := by decide +kernel
private theorem row28 : cellsCheck (28 : Fin 50)=true := by decide +kernel
private theorem row29 : cellsCheck (29 : Fin 50)=true := by decide +kernel
private theorem row30 : cellsCheck (30 : Fin 50)=true := by decide +kernel
private theorem row31 : cellsCheck (31 : Fin 50)=true := by decide +kernel
private theorem row32 : cellsCheck (32 : Fin 50)=true := by decide +kernel
private theorem row33 : cellsCheck (33 : Fin 50)=true := by decide +kernel
private theorem row34 : cellsCheck (34 : Fin 50)=true := by decide +kernel
private theorem row35 : cellsCheck (35 : Fin 50)=true := by decide +kernel
private theorem row36 : cellsCheck (36 : Fin 50)=true := by decide +kernel
private theorem row37 : cellsCheck (37 : Fin 50)=true := by decide +kernel
private theorem row38 : cellsCheck (38 : Fin 50)=true := by decide +kernel
private theorem row39 : cellsCheck (39 : Fin 50)=true := by decide +kernel
private theorem row40 : cellsCheck (40 : Fin 50)=true := by decide +kernel
private theorem row41 : cellsCheck (41 : Fin 50)=true := by decide +kernel
private theorem row42 : cellsCheck (42 : Fin 50)=true := by decide +kernel
private theorem row43 : cellsCheck (43 : Fin 50)=true := by decide +kernel
private theorem row44 : cellsCheck (44 : Fin 50)=true := by decide +kernel
private theorem row45 : cellsCheck (45 : Fin 50)=true := by decide +kernel
private theorem row46 : cellsCheck (46 : Fin 50)=true := by decide +kernel
private theorem row47 : cellsCheck (47 : Fin 50)=true := by decide +kernel
private theorem row48 : cellsCheck (48 : Fin 50)=true := by decide +kernel
private theorem row49 : cellsCheck (49 : Fin 50)=true := by decide +kernel

theorem cells_checked (k : Fin 50) : cellsCheck k=true := by
  fin_cases k
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
end H35Label
#print axioms H35Label.cells_checked
