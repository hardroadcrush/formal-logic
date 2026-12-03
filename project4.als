//project version 4

sig student {}
sig project {
	hasWorkers: set student
}
sig group {
	hasStudents: set student,
	projectName: one project
}
fact {
	//no of students in each group is from 1 to 3
	all g:group | #g.hasStudents>0 and #g.hasStudents<4

	//all students are in atleast one group
	all s:student | some g:group | s in g.hasStudents

	//no two groups have same set of students
  	no g,h:group | g!=h and g.hasStudents= h.hasStudents

	//hasStudents and hasWorkers are equal if 
	//projectName is appropriate
	all p:project | all g:group | g.projectName = p iff
						{g.hasStudents = p.hasWorkers}	

	//every group has a unique project
	all p:project | one g:group | g.projectName = p
	

}
run {} for 3
