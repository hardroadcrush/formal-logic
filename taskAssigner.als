sig employee {
	has: set task
}
sig task {
	presentState: one taskState
}
pred canAssign[ e:employee , t:task] {}

fact assignablility {
	all t:task , e:employee |
 (t.presentState = incomplete) and t not in {employee}.has and 
	#e.has<3 implies canAssign[e,t]  
}
enum taskState {
	incomplete, complete
}
fact {
//	all e:employee | some t:task | t in e.has 
	all t:task | all e:employee | t in e.has implies t.presentState = incomplete
	all t: task | all e:employee | t in e.has implies t not in {employee-e}.has
	all e:employee | #e.has <= 3 and #e.has > 0
}

