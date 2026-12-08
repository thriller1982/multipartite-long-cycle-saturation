import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q23_2 : qGoal base v23 e2 :=
  qIndexed_sound base (p:=[v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v12, v13, v9, v25, v24, v27, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e16, e15, e12, e36, e33, e35, e38, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q23_3 : qGoal base v23 e3 :=
  qIndexed_sound base (p:=[v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v0, v1, v6, v8, v5, v7, v2, v3, v10, v27, v24, v25, v21, v20, v22, v26, v11, v4])
    (q:=[e26, e20, e17, e16, e19, e22, e21, e18, e12, e39, e0, e9, e5, e7, e4, e10, e2, e40, e38, e35, e33, e30, e27, e28, e31, e37, e41]) (by decide)

theorem q23_4 : qGoal base v23 e4 :=
  qIndexed_sound base (p:=[v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v12, v13, v9, v25, v24, v27, v10, v3, v8, v6, v4, v7, v2, v1, v0, v5])
    (q:=[e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e16, e15, e12, e36, e33, e35, e38, e40, e11, e5, e3, e6, e10, e1, e0, e8]) (by decide)

theorem q23_5 : qGoal base v23 e5 :=
  qIndexed_sound base (p:=[v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v12, v13, v9, v25, v24, v27, v10, v3, v8, v5, v0, v1, v2, v7, v4, v6])
    (q:=[e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e16, e15, e12, e36, e33, e35, e38, e40, e11, e7, e8, e0, e1, e10, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
