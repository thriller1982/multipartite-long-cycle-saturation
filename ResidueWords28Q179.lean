import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q17_2 : qGoal base v17 e2 :=
  qIndexed_sound base (p:=[v17, v16, v19, v23, v27, v24, v26, v11, v15, v12, v13, v9, v25, v21, v20, v22, v18, v14, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e21, e23, e26, e32, e35, e34, e37, e14, e17, e15, e12, e36, e30, e27, e28, e25, e19, e13, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q17_3 : qGoal base v17 e3 :=
  qIndexed_sound base (p:=[v17, v16, v18, v14, v10, v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4])
    (q:=[e21, e22, e19, e13, e40, e2, e10, e4, e7, e5, e9, e0, e39, e12, e15, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41]) (by decide)

theorem q17_4 : qGoal base v17 e4 :=
  qIndexed_sound base (p:=[v17, v16, v19, v23, v27, v24, v26, v11, v15, v12, v13, v9, v25, v21, v20, v22, v18, v14, v10, v3, v8, v6, v4, v7, v2, v1, v0, v5])
    (q:=[e21, e23, e26, e32, e35, e34, e37, e14, e17, e15, e12, e36, e30, e27, e28, e25, e19, e13, e40, e11, e5, e3, e6, e10, e1, e0, e8]) (by decide)

theorem q17_5 : qGoal base v17 e5 :=
  qIndexed_sound base (p:=[v17, v16, v19, v23, v27, v24, v26, v11, v15, v12, v13, v9, v25, v21, v20, v22, v18, v14, v10, v3, v8, v5, v0, v1, v2, v7, v4, v6])
    (q:=[e21, e23, e26, e32, e35, e34, e37, e14, e17, e15, e12, e36, e30, e27, e28, e25, e19, e13, e40, e11, e7, e8, e0, e1, e10, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
