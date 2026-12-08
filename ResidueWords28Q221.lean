import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q21_2 : qGoal base v21 e2 :=
  qIndexed_sound base (p:=[v21, v17, v16, v19, v15, v11, v26, v24, v25, v9, v13, v12, v14, v18, v22, v20, v23, v27, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e24, e21, e23, e20, e14, e37, e34, e33, e36, e12, e15, e16, e19, e25, e28, e29, e32, e38, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q21_3 : qGoal base v21 e3 :=
  qIndexed_sound base (p:=[v21, v25, v24, v27, v10, v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v20, v22, v26, v11, v4])
    (q:=[e30, e33, e35, e38, e40, e2, e10, e4, e7, e5, e9, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e29, e28, e31, e37, e41]) (by decide)

theorem q21_4 : qGoal base v21 e4 :=
  qIndexed_sound base (p:=[v21, v17, v16, v19, v15, v11, v26, v24, v25, v9, v13, v12, v14, v18, v22, v20, v23, v27, v10, v3, v8, v6, v4, v7, v2, v1, v0, v5])
    (q:=[e24, e21, e23, e20, e14, e37, e34, e33, e36, e12, e15, e16, e19, e25, e28, e29, e32, e38, e40, e11, e5, e3, e6, e10, e1, e0, e8]) (by decide)

theorem q21_5 : qGoal base v21 e5 :=
  qIndexed_sound base (p:=[v21, v17, v16, v19, v15, v11, v26, v24, v25, v9, v13, v12, v14, v18, v22, v20, v23, v27, v10, v3, v8, v5, v0, v1, v2, v7, v4, v6])
    (q:=[e24, e21, e23, e20, e14, e37, e34, e33, e36, e12, e15, e16, e19, e25, e28, e29, e32, e38, e40, e11, e7, e8, e0, e1, e10, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
