//project version 2
sig student {}
sig group {
	has: set student
}
fact {
	//no of students from 1 to 3
	all g:group | #g.has>0 and #g.has<4
	
	//all students are in exactly one group
	all k:student | one g:group | k in g.has	

}
assert outOfBounds {
	no g:group | #g.has=2
}
assert studCount {
	one k:group | #k.has>5
}

//check studCount for exactly 2 group ,  50 student
check outOfBounds for exactly 2 group ,  50 student

//run {} for 4 but 2 group, 6 student
