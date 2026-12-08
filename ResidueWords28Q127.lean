import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q12_4 : qGoal base v12 e4 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v27, v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v10, v3, v8, v6, v4, v7, v2, v1, v0, v5])
    (q:=[e15, e12, e36, e33, e35, e32, e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e13, e40, e11, e5, e3, e6, e10, e1, e0, e8]) (by decide)

theorem q12_5 : qGoal base v12 e5 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v27, v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v10, v3, v8, v5, v0, v1, v2, v7, v4, v6])
    (q:=[e15, e12, e36, e33, e35, e32, e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e13, e40, e11, e7, e8, e0, e1, e10, e6, e3]) (by decide)

theorem q12_6 : qGoal base v12 e6 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v26, v22, v20, v21, v17, v16, v18, v14, v10, v27, v23, v19, v15, v11, v4, v6, v8, v3, v2, v1, v0, v5, v7])
    (q:=[e15, e12, e36, e33, e34, e31, e28, e27, e24, e21, e22, e19, e13, e38, e32, e26, e20, e14, e41, e3, e5, e11, e2, e1, e0, e8, e4]) (by decide)

theorem q12_7 : qGoal base v12 e7 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v27, v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v10, v3, v2, v1, v0, v5, v7, v4, v6, v8])
    (q:=[e15, e12, e36, e33, e35, e32, e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e13, e40, e2, e1, e0, e8, e4, e6, e3, e5]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
