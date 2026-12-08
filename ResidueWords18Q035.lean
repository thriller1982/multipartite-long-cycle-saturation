import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_5 : qGoal base v5 e5 :=
  qIndexed_sound base (p:=[v5, v8, v3, v2, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v6])
    (q:=[e7, e11, e2, e10, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e9]) (by decide)

theorem q5_6 : qGoal base v5 e6 :=
  qIndexed_sound base (p:=[v5, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v6, v4])
    (q:=[e4, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e5, e3]) (by decide)

theorem q5_7 : qGoal base v5 e7 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8])
    (q:=[e4, e6, e3, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11]) (by decide)

theorem q5_8 : qGoal base v5 e8 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0])
    (q:=[e4, e6, e3, e9, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
