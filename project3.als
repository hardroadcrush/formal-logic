//project version 3

sig student {}
sig group {
	has: set student,
	projectName: one project
}
fact {
	//no of students from 1 to 3
	all g:group | #g.has>0 and #g.has<4
	
	//all students are in exactly one group
	all k:student | one g:group | k in g.has	

}

sig project {
	hasWorkers: set student
}
fact {
	all g:group | one k:g.projectName | k not in {group-g}.projectName
	all p:project | one g:group | g.projectName = p
	/*
	all p:project |all g:group | 
			g.projectName = p implies {
				{all r:g.has | r in p.hasWorkers }
					and 
				{all j:p.hasWorkers | j in g.has}
		}
	*/
	//the above fact can be written as
	all p:project | all g:group | 
		g.projectName =p iff {p.hasWorkers = g.has}	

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


//check outOfBounds for exactly 2 group ,  50 student
//check studCount for exactly 2 group ,  50 student


run {} for 4 but 2 group, 6 student
